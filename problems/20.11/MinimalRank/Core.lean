import MinimalRank.Basic

/-!
# Kourovka Notebook 20.11

The two assumptions in `FiniteResults` concern only finitely generated inputs.
The greedy construction transfers their conclusions to every subgroup admitting
a finite-rank overgroup. This module does not require the diagonal bound.
-/

namespace MinimalRank

variable {H : Type*} [Group H] {F : Subgroup H} {r m : ℕ}

/-- Closure under the ambient subgroup operations. -/
structure Stable (C : Set (Subgroup H)) : Prop where
  join : ∀ {K L}, K ∈ C → L ∈ C → K ⊔ L ∈ C
  meet : ∀ {K L}, K ∈ C → L ∈ C → K ⊓ L ∈ C

/-- Free-group inputs, at finite sets of generators only. The first follows
from Takahasi's theorem. The second is Jaikin-Zapirain, Corollary 1.5. -/
structure FiniteResults (H : Type*) [Group H] : Prop where
  finite : ∀ (s : Finset H) {n}, IsMinRank (gen s) n → (crit (gen s) n).Finite
  stable : ∀ (s : Finset H) {n}, IsMinRank (gen s) n → Stable (crit (gen s) n)

/-- A nonempty finite family closed under both operations has both extrema. -/
theorem extrema {C : Set (Subgroup H)} (fin : C.Finite) (ne : C.Nonempty) (st : Stable C) :
    (∃ U, IsGreatest C U) ∧ (∃ D, IsLeast C D) := by
  obtain ⟨U, hU, hu⟩ := fin.exists_maximal_wrt id C ne
  obtain ⟨D, hD, hd⟩ := fin.exists_minimal_wrt id C ne
  refine ⟨⟨U, hU, ?_⟩, ⟨D, hD, ?_⟩⟩
  · intro K hK
    have e : U = U ⊔ K := hu _ (st.join hU hK) le_sup_left
    exact le_sup_right.trans e.ge
  · intro K hK
    have e : D = D ⊓ K := hd _ (st.meet hD hK) inf_le_left
    exact e.le.trans inf_le_right

theorem finite_greatest (T : FiniteResults H) (h : IsMinRank F r)
    (bound : AtMost F m) : ∃ U, IsGreatest (crit F r) U := by
  obtain ⟨s, _, rfl⟩ := bound
  exact (extrema (T.finite s h) h.attained (T.stable s h)).1

/-- Each step chooses one element outside the current greatest minimizer. -/
theorem greedy (T : FiniteResults H) (h : IsMinRank F r) (n : ℕ) (hn : n ≤ r) :
    ∃ s : Finset H, gen s ≤ F ∧ s.card = n ∧ IsMinRank (gen s) n := by
  classical
  induction n with
  | zero =>
    refine ⟨∅, gen_le.mpr (by simp), rfl, ⟨_, le_rfl, gen_bound ∅⟩, ?_⟩
    exact fun _ _ => Nat.zero_le _
  | succ n ih =>
    obtain ⟨s, hs, hc, hm⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨U, hu, hmax⟩ := finite_greatest T hm (gen_bound s)
    have hx : ∃ x ∈ F, x ∉ U := by
      by_contra! hsub
      exact (Nat.not_succ_le_self n) (hn.trans (h.lower (fun {x} hx => hsub x hx) hu.2))
    obtain ⟨x, hxF, hxU⟩ := hx
    have hxs : x ∉ s := fun he => hxU (hu.1 (gen_mem he))
    have count : (insert x s).card = n + 1 := by rw [Finset.card_insert_of_not_mem hxs, hc]
    refine ⟨insert x s, gen_le.mpr ?_, count, ⟨_, le_rfl, insert x s, count.le, rfl⟩, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | he
      · exact hxF
      · exact hs (gen_mem he)
    · intro K m hsub hbound
      apply Nat.succ_le_of_lt
      apply Nat.lt_of_not_ge
      intro hlt
      obtain ⟨t, ht, heq⟩ := hbound
      have hK : K ∈ crit (gen s) n :=
        ⟨gen_le.mpr fun y hy => gen_le.mp hsub y (Finset.mem_insert_of_mem hy),
          t, ht.trans hlt, heq⟩
      exact hxU (hmax hK (gen_le.mp hsub x (Finset.mem_insert_self x s)))

/-- The minimizers for F are precisely the minimizers for the chosen finite set
that contain F. The containment condition is preserved by both operations. -/
theorem restrict_family (T : FiniteResults H) (h : IsMinRank F r) :
    (crit F r).Finite ∧ Stable (crit F r) := by
  obtain ⟨s, hs, _, hm⟩ := greedy T h r le_rfl
  have sub : crit F r ⊆ crit (gen s) r := fun _ he => ⟨hs.trans he.1, he.2⟩
  have st := T.stable s hm
  refine ⟨(T.finite s hm).subset sub, ?_, ?_⟩
  · intro K L hk hl
    exact ⟨hk.1.trans le_sup_left, (st.join (sub hk) (sub hl)).2⟩
  · intro K L hk hl
    exact ⟨le_inf hk.1 hl.1, (st.meet (sub hk) (sub hl)).2⟩

/-- All four conclusions of 20.11, plus finiteness, without finite generation of F. -/
theorem kourovka_20_11 (T : FiniteResults H) (h : IsMinRank F r) :
    (crit F r).Finite ∧
    (∃ U, IsGreatest (crit F r) U) ∧
    (∀ K ∈ crit F r, ∀ L ∈ crit F r, K ⊔ L ∈ crit F r) ∧
    (∃ D, IsLeast (crit F r) D) ∧
    (∀ K ∈ crit F r, ∀ L ∈ crit F r, K ⊓ L ∈ crit F r) := by
  obtain ⟨fin, st⟩ := restrict_family T h
  obtain ⟨upper, lower⟩ := extrema fin h.attained st
  exact ⟨fin, upper, fun _ a _ b => st.join a b, lower, fun _ a _ b => st.meet a b⟩

end MinimalRank
