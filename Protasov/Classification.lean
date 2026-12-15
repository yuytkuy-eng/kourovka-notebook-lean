import Protasov.Basis

/-!
# Which countable groups admit a counterexample topology?

A countable group admits such a Hausdorff group topology if and only if it
admits a nondiscrete Hausdorff group topology. The two topologies need not agree.
-/

open Set Filter Topology
namespace Protasov
open Words

namespace Words.Tower
variable {G : Type*} [Group G] {e : ℕ → G} (T : Tower e)

section
variable (he : Repeats e) [t : TopologicalSpace G] (ht : t = (T.basis he).topology)
include ht

lemma next_weight {U : Set G} (hU : IsOpen U) {x : G} (hx : x ∈ U) :
    ∃ y ∈ U, T.weight y = T.weight x + 1 := by
  subst t
  letI := (T.basis he).topology
  obtain ⟨V, ⟨A, hA, k, rfl⟩, h⟩ := ((T.basis he).nhds_hasBasis x).mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨n, ha, hn⟩ := Ultrafilter.nonempty_of_mem
    (large_inter hA (large_tail (max (T.height x) k)))
  change max (T.height x) k ≤ n at hn
  exact ⟨x * T.a n, h ⟨_, T.step_mem ha (by omega : k ≤ n), rfl⟩,
    T.weight_step (T.height_le.mp (by omega))⟩

lemma all_weights {U : Set G} (hU : IsOpen U) {x : G} (hx : x ∈ U)
    (m : ℕ) (hm : T.weight x ≤ m) : ∃ y ∈ U, T.weight y = m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨x, hx, rfl⟩
  | succ m _ ih =>
    obtain ⟨y, hy, hy'⟩ := ih
    obtain ⟨z, hz, hz'⟩ := T.next_weight he ht hU hy
    exact ⟨z, hz, hz'.trans (congrArg Nat.succ hy')⟩

lemma partition :
    ∃ D : ℕ → Set G, (∀ i, Dense (D i) ∧ (D i).Nonempty) ∧
      (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = univ := by
  let D := fun i : ℕ => {x | (Nat.unpair (T.weight x)).1 = i}
  have hd (i : ℕ) : Dense (D i) := by
    refine dense_iff_inter_open.mpr ?_
    rintro U hU ⟨x, hx⟩
    obtain ⟨y, hy, heq⟩ := T.all_weights he ht hU hx _ (Nat.right_le_pair i (T.weight x))
    refine ⟨y, hy, ?_⟩
    change (Nat.unpair (T.weight y)).1 = i
    rw [heq, Nat.unpair_pair]
  refine ⟨D, fun i => ⟨hd i, (hd i).nonempty⟩, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)
  · exact iUnion_eq_univ_iff.mpr fun x => ⟨(Nat.unpair (T.weight x)).1, rfl⟩

theorem missed_open (F : ℕ → Set G) (hf : ∀ n, (F n).Finite) (hp : PointFinite F) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ m : ℕ, ∃ n > m, F n ∩ U = ∅ := by
  subst t
  letI := (T.basis he).topology
  have hu : ∀ A, ∀ x ∈ T.basic A 0, 0 < T.height x - 1 → T.height x - 1 ∈ A := by
    intro A x hx hpos
    refine T.detect hx ?_
    intro heq
    have h0 : T.height 1 ≤ 0 := T.height_le.mpr (by rw [T.start]; exact rfl)
    rw [heq] at hpos
    omega
  obtain ⟨A, hA, hmiss⟩ := missed _ T.finite_rank (fun A => T.basic A 0) hu hf hp
  have hn : T.basic A 0 ∈ 𝓝 (1 : G) := (T.basis he).mem_nhds_one ⟨A, hA, 0, rfl⟩
  refine ⟨interior (T.basic A 0), isOpen_interior, mem_interior_iff_mem_nhds.mpr hn, ?_⟩
  intro m
  obtain ⟨n, hl, hem⟩ := hmiss m
  refine ⟨n, hl, Set.eq_empty_of_subset_empty ?_⟩
  exact (inter_subset_inter_right _ interior_subset).trans hem.subset
end
end Words.Tower

/-- A characterization at the level of abstract countable groups. -/
theorem classification (G : Type*) [Group G] [Countable G] :
    (∃ _ : TopologicalSpace G, IsTopologicalGroup G ∧ T2Space G ∧ ¬ DiscreteTopology G) ↔
    (∃ _ : TopologicalSpace G, IsTopologicalGroup G ∧ T2Space G ∧
      (∃ D : ℕ → Set G, (∀ i, Dense (D i) ∧ (D i).Nonempty) ∧
        (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = univ) ∧
      ∀ F : ℕ → Set G, (∀ n, (F n).Finite) → PointFinite F →
        ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧ ∀ m : ℕ, ∃ n > m, F n ∩ U = ∅) := by
  constructor
  · rintro ⟨t, hg, h2, hnd⟩
    obtain ⟨e, he⟩ := repeated_enumeration G
    have hs : Function.Surjective e := fun x => by
      obtain ⟨n, _, hn⟩ := he x 0
      exact ⟨n, hn⟩
    obtain ⟨T⟩ := tower_exists e hnd hs
    exact ⟨(T.basis he).topology, (T.basis he).isTopologicalGroup, T.hausdorff he,
      T.partition he (t := (T.basis he).topology) rfl,
      T.missed_open he (t := (T.basis he).topology) rfl⟩
  · rintro ⟨t, hg, h2, ⟨D, hd, hdis, _⟩, _⟩
    refine ⟨t, hg, h2, ?_⟩
    intro hdsc
    have hopen : IsOpen ({1} : Set G) := discreteTopology_iff_isOpen_singleton_one.mp hdsc
    have h (i : ℕ) : (1 : G) ∈ D i := by
      obtain ⟨x, hx, hx'⟩ := dense_iff_inter_open.mp (hd i).1 _ hopen (singleton_nonempty _)
      exact (Set.mem_singleton_iff.mp hx) ▸ hx'
    exact Set.disjoint_left.mp (hdis (by decide : (0 : ℕ) ≠ 1)) (h 0) (h 1)

end Protasov
