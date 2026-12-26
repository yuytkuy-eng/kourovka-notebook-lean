import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel

/-!
# Finite levels in an arbitrary countably infinite abelian group

For the n-th direction, nonzero multiples with coefficient of absolute value
at most n+1 must avoid the old difference set. Multiples that vanish are allowed.
-/

open Set
namespace Protasov

variable {G : Type*} [AddCommGroup G]

private lemma avoid_aux {D : Set G} (hD : D.Finite) {M : Set ℤ} (hM : M.Finite) :
    ∀ H : Set G, H.Infinite → (∀ x ∈ H, ∀ y ∈ H, x - y ∈ H) →
      ∀ T : Set G, T.Finite →
        ∃ g ∈ H, g ∉ T ∧ ∀ z ∈ M, z • g ≠ 0 → z • g ∉ D := by
  induction M, hM using Set.Finite.induction_on with
  | empty =>
    intro H hH _ T hT
    obtain ⟨g, hg, hgT⟩ := (hH.diff hT).nonempty
    exact ⟨g, hg, hgT, fun _ hz => False.elim hz⟩
  | @insert a M _ _ ih =>
    intro H hH hsub T hT
    let K := {x ∈ H | a • x = 0}
    by_cases hk : K.Finite
    · -- Every nonempty fibre on H is a translate of the finite kernel.
      let fibre := fun d : G => {x ∈ H | a • x = d}
      have hf : ∀ d, (fibre d).Finite := by
        intro d
        rcases (fibre d).eq_empty_or_nonempty with h | ⟨x, hx, hax⟩
        · rw [h]
          exact finite_empty
        refine (hk.image (fun y => y + x)).subset ?_
        rintro y ⟨hy, hay⟩
        refine ⟨y - x, ⟨hsub _ hy _ hx, ?_⟩, sub_add_cancel _ _⟩
        rw [zsmul_sub, hay, hax, sub_self]
      obtain ⟨g, hg, hgT, good⟩ := ih H hH hsub (T ∪ ⋃ d ∈ D, fibre d)
        (hT.union (hD.biUnion fun d _ => hf d))
      refine ⟨g, hg, fun h => hgT (Or.inl h), ?_⟩
      intro z hz hne
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · intro h
        exact hgT (Or.inr (Set.mem_biUnion h ⟨hg, rfl⟩))
      · exact good z hz hne
    · -- An infinite kernel lets us force the new multiple to be zero.
      have hks : ∀ x ∈ K, ∀ y ∈ K, x - y ∈ K := by
        intro x hx y hy
        exact ⟨hsub _ hx.1 _ hy.1, by rw [zsmul_sub, hx.2, hy.2, sub_self]⟩
      obtain ⟨g, hg, hgT, good⟩ := ih K hk hks T hT
      refine ⟨g, hg.1, hgT, ?_⟩
      intro z hz hne
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact (hne hg.2).elim
      · exact good z hz hne

/-- The old levels and their new nontrivial translates are disjoint. -/
lemma fresh_direction [Infinite G] {S : Set G} (hS : S.Finite) (n : ℕ) :
    ∃ g : G, g ≠ 0 ∧ ∀ x ∈ S, ∀ z : ℤ, z.natAbs ≤ n + 1 →
      z • g ≠ 0 → x + z • g ∉ S := by
  have hZ : {z : ℤ | z.natAbs ≤ n + 1}.Finite := by
    refine (Set.finite_Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).subset ?_
    intro z hz
    change z.natAbs ≤ n + 1 at hz
    exact ⟨by omega, by omega⟩
  obtain ⟨g, _, hg, h⟩ := avoid_aux (hS.image2 (· - ·) hS) hZ univ infinite_univ
    (fun _ _ _ _ => mem_univ _) {0} (finite_singleton 0)
  refine ⟨g, hg, ?_⟩
  intro x hx z hz hn hy
  exact h z hz hn ⟨_, hy, x, hx, add_sub_cancel_left _ _⟩

structure Levels (G : Type*) [AddCommGroup G] where
  stage : ℕ → Set G
  step : ℕ → G
  finite : ∀ n, (stage n).Finite
  start : stage 0 = {0}
  cover : ∀ x, ∃ n, x ∈ stage n
  nonzero : ∀ n, step n ≠ 0
  advance : ∀ n, ∀ x ∈ stage n, ∀ z : ℤ, z.natAbs ≤ n + 1 →
    x + z • step n ∈ stage (n + 1)
  fresh : ∀ n, ∀ x ∈ stage n, ∀ z : ℤ, z.natAbs ≤ n + 1 →
    z • step n ≠ 0 → x + z • step n ∉ stage n

theorem levels_exist (G : Type*) [AddCommGroup G] [Countable G] [Infinite G] :
    Nonempty (Levels G) := by
  obtain ⟨e, he⟩ := exists_surjective_nat G
  let FiniteSet := {S : Set G // S.Finite}
  choose g hg using fun (n : ℕ) (S : FiniteSet) => fresh_direction S.property n
  let grow (n : ℕ) (S : FiniteSet) : FiniteSet :=
    ⟨insert (e n) (image2 (fun x z => x + z • g n S) S.val
      (Set.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1))),
      (S.property.image2 _ (Set.finite_Icc _ _)).insert _⟩
  let P : ℕ → FiniteSet := Nat.rec ⟨{0}, finite_singleton 0⟩ grow
  refine ⟨⟨fun n => (P n).val, fun n => g n (P n), fun n => (P n).property, rfl,
    ?_, fun n => (hg n (P n)).1, ?_, fun n => (hg n (P n)).2⟩⟩
  · intro x
    obtain ⟨n, rfl⟩ := he x
    exact ⟨n+1, Or.inl rfl⟩
  · intro n x hx z hz
    exact Or.inr ⟨x, hx, z, ⟨by omega, by omega⟩, rfl⟩

namespace Levels
variable (L : Levels G)

lemma mono : Monotone L.stage := by
  refine monotone_nat_of_le_succ (fun n x hx => ?_)
  simpa using L.advance n x hx 0 (by simp)

lemma zero_mem (n : ℕ) : 0 ∈ L.stage n :=
  L.mono (Nat.zero_le n) (by rw [L.start]; exact rfl)

open Classical in
noncomputable def height (x : G) : ℕ := Nat.find (L.cover x)

lemma at_height (x : G) : x ∈ L.stage (L.height x) := by
  classical
  exact Nat.find_spec (L.cover x)

lemma height_le {x : G} {n : ℕ} : L.height x ≤ n ↔ x ∈ L.stage n := by
  classical
  exact ⟨fun h => L.mono h (L.at_height x), fun h => Nat.find_min' (L.cover x) h⟩

lemma height_add {n : ℕ} {x : G} (hx : x ∈ L.stage n) {z : ℤ} (hz : z.natAbs ≤ n + 1)
    (hne : z • L.step n ≠ 0) : L.height (x + z • L.step n) = n + 1 := by
  have h := L.height_le.mpr (L.advance n x hx z hz)
  have h' := mt L.height_le.mp (L.fresh n x hx z hz hne)
  omega

lemma finite_initial (m : ℕ) : {x | L.height x ≤ m}.Finite :=
  (L.finite m).subset fun _ hx => L.height_le.mp hx

/-- A weight that increases by one along every sufficiently late direction. -/
noncomputable def weightAt : ℕ → G → ℕ := by
  classical
  exact Nat.rec (fun _ => 0) fun n w x =>
    if x ∈ L.stage n then w x else w (x - L.step n) + 1

noncomputable def weight (x : G) := L.weightAt (L.height x) x

lemma weight_stable {x : G} {n : ℕ} (h : x ∈ L.stage n) :
    L.weightAt n x = L.weight x := by
  have hn := L.height_le.mpr h
  clear h
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hx := L.height_le.mp hn
    classical
    change (if x ∈ L.stage n then L.weightAt n x else L.weightAt n (x - L.step n) + 1) = _
    rw [if_pos hx, ih]

lemma weight_step {x : G} {n : ℕ} (hx : x ∈ L.stage n) :
    L.weight (x + L.step n) = L.weight x + 1 := by
  classical
  have he : L.height (x + L.step n) = n + 1 := by
    simpa using L.height_add hx (z := 1) (by simp) (by simpa using L.nonzero n)
  have hnot : x + L.step n ∉ L.stage n := fun h => by
    have := L.height_le.mpr h
    omega
  unfold weight
  rw [he]
  change (if x + L.step n ∈ L.stage n then L.weightAt n (x + L.step n)
    else L.weightAt n (x + L.step n - L.step n) + 1) = L.weight x + 1
  rw [if_neg hnot, add_sub_cancel_right, L.weight_stable hx]

end Levels
end Protasov
