import Protasov.Words

/-!
# Choosing successive elements using a nondiscrete Hausdorff group topology

At each step only finitely many continuous maps must avoid finitely many
points. Once the sequence is chosen, the original topology will not be used.
-/

open Set Filter Topology Function
namespace Protasov.Words
variable {G : Type*} [Group G] (e : ℕ → G)

structure Data (G : Type*) where
  seq : ℕ → G
  old : Set G
  fin : old.Finite

def Good (d : Data G) (n : ℕ) (a : G) : Prop :=
  (∀ x ∈ d.old, x * a ∉ d.old) ∧
  ∀ f ∈ W e univ 0 (n+1), f (update d.seq n a) ∈ d.old →
    f (update d.seq n a) = f (update d.seq n 1)

section
variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

omit [IsTopologicalGroup G] in
lemma rigid_near_one {D : Set G} (hd : D.Finite) {f : G → G} (hf : Continuous f) :
    ∀ᶠ y in 𝓝 (1 : G), f y ∈ D → f y = f 1 := by
  have h : ∀ᶠ y in 𝓝 (1 : G), ∀ b ∈ D, f y = b → b = f 1 := by
    rw [eventually_all_finite hd]
    intro b _
    by_cases hb : f 1 = b
    · exact Eventually.of_forall fun _ _ => hb.symm
    · exact (hf.continuousAt.eventually_ne hb).mono fun _ h' he => (h' he).elim
  exact h.mono fun y hy hD => hy _ hD rfl

lemma choose_one (hnd : ¬ DiscreteTopology G) (d : Data G) (n : ℕ) :
    ∃ a : G, Good e d n a := by
  have h1 : ∀ᶠ a in 𝓝 (1 : G), ∀ x ∈ d.old, x * a ∈ d.old → x * a = x * 1 := by
    rw [eventually_all_finite d.fin]
    intro x _
    exact rigid_near_one d.fin (f := fun a => x*a) (continuous_const.mul continuous_id)
  have h2 : ∀ᶠ a in 𝓝 (1 : G), ∀ f ∈ W e univ 0 (n+1), f (update d.seq n a) ∈ d.old →
      f (update d.seq n a) = f (update d.seq n 1) := by
    rw [eventually_all_finite (finite e _ _ _)]
    intro f hf
    have hc : Continuous fun a => update d.seq n a :=
      (continuous_update (π := fun _ : ℕ => G) n).comp
        ((show Continuous (fun _ : G => d.seq) from continuous_const).prodMk continuous_id)
    exact rigid_near_one d.fin ((continuous e hf).comp hc)
  apply Classical.byContradiction
  intro hn
  have h : ({1} : Set G) ∈ 𝓝 (1 : G) := by
    refine Filter.mem_of_superset (h1.and h2) ?_
    rintro a ⟨ha, hb⟩
    apply Classical.byContradiction
    intro hne
    exact hn ⟨a, fun x hx hxa => hne (mul_left_cancel (ha x hx hxa)), hb⟩
  apply hnd
  apply discreteTopology_of_isOpen_singleton_one
  rw [isOpen_iff_mem_nhds]
  rintro x (rfl : x = 1)
  exact h

end

/-- A sequence and an exhaustion by finite sets, together with the condition
that any word value already in the old stage survives erasing the last input. -/
structure Tower (e : ℕ → G) where
  a : ℕ → G
  P : ℕ → Set G
  fin : ∀ n, (P n).Finite
  start : P 0 = {1}
  cover : ∀ x, ∃ n, x ∈ P n
  inc : Monotone P
  fresh : ∀ n, ∀ x ∈ P n, x * a n ∉ P n ∧ x * a n ∈ P (n+1)
  values : ∀ n, ∀ f ∈ W e univ 0 (n+1), f a ∈ P (n+1)
  preserve : ∀ n, ∀ f ∈ W e univ 0 (n+1), f a ∈ P n → f a = f (update a n 1)

def grow (n : ℕ) (d : Data G) (x : G) : Data G :=
  let v := update d.seq n x
  ⟨v, insert (e n) (d.old ∪ ((fun y => y * x) '' d.old ∪
    (fun f : Expr G => f v) '' W e univ 0 (n+1))),
    (d.fin.union ((d.fin.image _).union ((finite e _ _ _).image _))).insert _⟩

theorem tower_exists [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (hnd : ¬ DiscreteTopology G) (he : Surjective e) : Nonempty (Tower e) := by
  classical
  choose pick good using choose_one e hnd
  let D : ℕ → Data G := Nat.rec ⟨1, {1}, finite_singleton _⟩
    (fun n d => grow e n d (pick d n))
  let a := fun n => pick (D n) n
  have seqD : ∀ n, (D (n+1)).seq = update (D n).seq n (a n) := fun _ => rfl
  have stay : ∀ i n, i < n → (D n).seq i = a i := by
    intro i n hi
    induction n with
    | zero => omega
    | succ n ih =>
      rw [seqD]
      by_cases h : i = n
      · rw [h, update_self]
      · rw [update_of_ne h]
        exact ih (by omega)
  have eval : ∀ n, ∀ f ∈ W e univ 0 (n+1), f a = f (update (D n).seq n (a n)) := by
    intro n f hf
    rw [← seqD]
    exact agree e hf fun i _ hi => (stay i _ (by omega : i < n+1)).symm
  refine ⟨⟨a, fun n => (D n).old, fun n => (D n).fin, rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n+1, Or.inl rfl⟩
  · exact monotone_nat_of_le_succ fun _ _ hx => Or.inr (Or.inl hx)
  · intro n x hx
    exact ⟨(good (D n) n).1 x hx, Or.inr (Or.inr (Or.inl ⟨x, hx, rfl⟩))⟩
  · intro n f hf
    exact Or.inr (Or.inr (Or.inr ⟨f, hf, (eval n f hf).symm⟩))
  · intro n f hf hp
    rw [eval n f hf] at hp ⊢
    refine ((good (D n) n).2 f hf hp).trans (agree e hf ?_)
    intro i _ hi
    by_cases h : i = n
    · rw [h, update_self, update_self]
    · rw [update_of_ne h, update_of_ne h]
      exact stay i n (by omega)

end Protasov.Words
