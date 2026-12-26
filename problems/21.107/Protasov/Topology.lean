import Protasov.Sums

/-!
# The topology and the dense partition

A basic open set permits small coefficients on a large set of directions.
The adjective "large" refers throughout to one fixed free ultrafilter.
-/

open Set Filter

namespace Protasov
lemma large_inter {A B : Set ℕ} (hA : A ∈ hyperfilter ℕ) (hB : B ∈ hyperfilter ℕ) :
    A ∩ B ∈ hyperfilter ℕ :=
  Ultrafilter.mem_coe.mp (inter_mem (Ultrafilter.mem_coe.mpr hA) (Ultrafilter.mem_coe.mpr hB))

lemma large_tail (n : ℕ) : Ici n ∈ hyperfilter ℕ :=
  Ultrafilter.mem_coe.mp (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))

namespace Levels

variable {G : Type*} [AddCommGroup G] (L : Levels G)
variable {A B : Set ℕ} {k l : ℕ} {x : G}

def patch (x : G) (A : Set ℕ) (k : ℕ) : Set G := {y | ∃ z ∈ L.ball A k, y = x + z}

lemma mem_patch (x : G) (A : Set ℕ) (k : ℕ) : x ∈ L.patch x A k :=
  ⟨0, L.zero_ball _ _, (add_zero _).symm⟩

lemma patch_mono (hAB : A ⊆ B) (hl : l ≤ k) :
    L.patch x A k ⊆ L.patch x B l := by
  rintro y ⟨z, hz, he⟩
  exact ⟨z, L.ball_mono hAB hl hz, he⟩

def topology : TopologicalSpace G where
  IsOpen U := ∀ x ∈ U, ∃ A ∈ hyperfilter ℕ, ∃ k, L.patch x A k ⊆ U
  isOpen_univ := fun _ _ => ⟨Ici 0, large_tail 0, 0, subset_univ _⟩
  isOpen_inter := by
    intro S T hS hT x hx
    obtain ⟨A, hA, k, hk⟩ := hS x hx.1
    obtain ⟨B, hB, l, hl⟩ := hT x hx.2
    exact ⟨A ∩ B, large_inter hA hB, max k l,
      Set.subset_inter ((L.patch_mono inter_subset_left (le_max_left k l)).trans hk)
        ((L.patch_mono inter_subset_right (le_max_right k l)).trans hl)⟩
  isOpen_sUnion := by
    intro S hS x hx
    obtain ⟨U, hU, hxU⟩ := hx
    obtain ⟨A, hA, k, h⟩ := hS U hU x hxU
    exact ⟨A, hA, k, h.trans (subset_sUnion_of_mem hU)⟩

section
variable [t : TopologicalSpace G] (ht : t = L.topology)
include ht

lemma open_iff {U : Set G} : IsOpen U ↔
    ∀ x ∈ U, ∃ A ∈ hyperfilter ℕ, ∃ k, L.patch x A k ⊆ U := by
  subst t
  rfl

lemma open_patch (x : G) (hA : A ∈ hyperfilter ℕ) (k : ℕ) :
    IsOpen (L.patch x A k) := by
  rw [L.open_iff ht]
  rintro y ⟨z, ⟨n, hz⟩, rfl⟩
  refine ⟨A ∩ Ici n, large_inter hA (large_tail n), k, ?_⟩
  rintro u ⟨w, hw, rfl⟩
  exact ⟨z + w, L.append_tail hz hw, add_assoc _ _ _⟩

lemma open_ball (hA : A ∈ hyperfilter ℕ) (k : ℕ) :
    IsOpen (L.ball A k) := by
  simpa [patch] using L.open_patch ht 0 hA k

theorem topologicalGroup : IsTopologicalAddGroup G where
  continuous_add := by
    refine continuous_def.mpr fun U hU => isOpen_prod_iff.mpr ?_
    intro x y hxy
    obtain ⟨A, hA, k, h⟩ := (L.open_iff ht).mp hU (x + y) hxy
    refine ⟨_, _, L.open_patch ht x hA (k+1), L.open_patch ht y hA (k+1),
      L.mem_patch _ _ _, L.mem_patch _ _ _, ?_⟩
    rintro ⟨_, _⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    change x + u + (y + v) ∈ U
    exact h ⟨u + v, L.ball_add hu hv, by abel⟩
  continuous_neg := by
    refine continuous_def.mpr fun U hU => (L.open_iff ht).mpr ?_
    intro x hx
    obtain ⟨A, hA, k, h⟩ := (L.open_iff ht).mp hU (-x) hx
    refine ⟨A, hA, k, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    change -(x + u) ∈ U
    exact h ⟨-u, L.ball_neg hu, by abel⟩

theorem hausdorff : T2Space G where
  t2 := by
    intro x y hxy
    let i := L.height (x - y) - 1
    have hA := (finite_singleton i).compl_mem_hyperfilter
    refine ⟨_, _, L.open_patch ht x hA 1, L.open_patch ht y hA 1,
      L.mem_patch _ _ _, L.mem_patch _ _ _, Set.disjoint_left.mpr ?_⟩
    rintro z ⟨u, hu, hx⟩ ⟨v, hv, hy⟩
    have he : x - y = v + -u := by
      calc
        x - y = x + u - y - u := by abel
        _ = y + v - y - u := by rw [← hx, hy]
        _ = v + -u := by abel
    have h : x - y ∈ L.ball ({i} : Set ℕ)ᶜ 0 := he.symm ▸ L.ball_add hv (L.ball_neg hu)
    exact L.index_mem h (sub_ne_zero.mpr hxy) (Set.mem_singleton i)

/-- Every open set has a point of each sufficiently large weight. -/
lemma next_weight {U : Set G} (hU : IsOpen U) {x : G} (hx : x ∈ U) :
    ∃ y ∈ U, L.weight y = L.weight x + 1 := by
  obtain ⟨A, hA, k, h⟩ := (L.open_iff ht).mp hU x hx
  obtain ⟨n, ha, hn⟩ := Ultrafilter.nonempty_of_mem
    (large_inter hA (large_tail (max (L.height x) (2 ^ k))))
  change max (L.height x) (2 ^ k) ≤ n at hn
  refine ⟨x + L.step n, h ⟨_, L.step_ball ha (by omega : 2 ^ k ≤ n + 1), rfl⟩, ?_⟩
  exact L.weight_step (L.height_le.mp (by omega))

lemma all_weights {U : Set G} (hU : IsOpen U) {x : G} (hx : x ∈ U)
    (m : ℕ) (hm : L.weight x ≤ m) : ∃ y ∈ U, L.weight y = m := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨x, hx, rfl⟩
  | succ m _ ih =>
    obtain ⟨y, hy, he⟩ := ih
    obtain ⟨z, hz, hz'⟩ := L.next_weight ht hU hy
    exact ⟨z, hz, hz'.trans (congrArg Nat.succ he)⟩

end

/-- Colour the weights with a map having arbitrarily large inputs of each colour. -/
def piece (i : ℕ) : Set G := {x | (Nat.unpair (L.weight x)).1 = i}

theorem dense_piece [t : TopologicalSpace G] (ht : t = L.topology) (i : ℕ) :
    Dense (L.piece i) := by
  refine dense_iff_inter_open.mpr ?_
  rintro U hU ⟨x, hx⟩
  obtain ⟨y, hy, he⟩ := L.all_weights ht hU hx _ (Nat.right_le_pair i (L.weight x))
  refine ⟨y, hy, ?_⟩
  change (Nat.unpair (L.weight y)).1 = i
  rw [he, Nat.unpair_pair]

theorem piece_disjoint : Pairwise fun i j => Disjoint (L.piece i) (L.piece j) := by
  intro i j hij
  exact Set.disjoint_left.mpr fun _ hi hj => hij (Eq.trans (Eq.symm hi) hj)

theorem piece_cover : (⋃ i, L.piece i) = univ :=
  iUnion_eq_univ_iff.mpr fun x => ⟨(Nat.unpair (L.weight x)).1, rfl⟩

end Levels
end Protasov
