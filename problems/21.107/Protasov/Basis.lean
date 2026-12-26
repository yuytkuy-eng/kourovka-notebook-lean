import Protasov.Tower
import Protasov.Topology
import Protasov.Obstruction

/-! # A new group topology constructed from words -/

open Set Filter Topology
open scoped Pointwise
namespace Protasov.Words

variable {G : Type*} [Group G] {e : ℕ → G}

def Repeats (e : ℕ → G) : Prop := ∀ x k, ∃ n ≥ k, e n = x

lemma repeated_enumeration (G : Type*) [Group G] [Countable G] :
    ∃ e : ℕ → G, Repeats e := by
  obtain ⟨f, hf⟩ := exists_surjective_nat G
  refine ⟨fun n => f (Nat.unpair n).1, ?_⟩
  intro x k
  obtain ⟨i, rfl⟩ := hf x
  exact ⟨Nat.pair i k, Nat.right_le_pair i k, by simp⟩

namespace Tower
variable (T : Tower e) {A B : Set ℕ} {k l : ℕ} {x y : G}

def basic (A : Set ℕ) (k : ℕ) : Set G :=
  {x | ∃ n, ∃ f ∈ W e A k n, f T.a = x}

lemma one_basic (A : Set ℕ) (k : ℕ) : 1 ∈ T.basic A k :=
  ⟨0, 1, unit_mem _ _ _ _, rfl⟩

lemma mul_basic (hx : x ∈ T.basic A (k+1)) (hy : y ∈ T.basic A (k+1)) :
    x * y ∈ T.basic A k := by
  obtain ⟨n, f, hf, rfl⟩ := hx
  obtain ⟨m, g, hg, rfl⟩ := hy
  have hf' := mono e (Subset.refl A) (le_max_left n m) hf
  have hg' := mono e (Subset.refl A) (le_max_right n m) hg
  exact ⟨max n m + 1, f * g, Or.inr (Or.inr (Or.inl ⟨f, hf', g, hg', rfl⟩)), rfl⟩

lemma inv_basic (hx : x ∈ T.basic A (k+1)) : x⁻¹ ∈ T.basic A k := by
  obtain ⟨n, f, hf, rfl⟩ := hx
  exact ⟨n+1, f⁻¹, Or.inr (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩))), rfl⟩

lemma conj_basic (hx : x ∈ T.basic A (k+1)) :
    e k * x * (e k)⁻¹ ∈ T.basic A k := by
  obtain ⟨n, f, hf, rfl⟩ := hx
  exact ⟨n+1, conj (e k) f, Or.inr (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩))), rfl⟩

lemma basic_mono (hab : A ⊆ B) (hkl : k ≤ l) : T.basic A l ⊆ T.basic B k := by
  suffices Antitone (T.basic B) by
    rintro _ ⟨n, f, hf, rfl⟩
    exact this hkl ⟨n, f, mono e hab le_rfl hf, rfl⟩
  refine antitone_nat_of_succ_le fun n z hz => ?_
  simpa using T.mul_basic hz (T.one_basic B (n+1))

lemma step_mem (hn : l ∈ A) (hkl : k ≤ l) : T.a l ∈ T.basic A k :=
  T.basic_mono (Subset.refl A) hkl
    ⟨1, proj l, Or.inr (Or.inl ⟨hn, rfl⟩), rfl⟩

lemma detect (hx : x ∈ T.basic A 0) (hne : x ≠ 1) : T.height x - 1 ∈ A := by
  obtain ⟨_, _, hf, rfl⟩ := hx
  exact T.rank_mem hf hne

def basis (he : Repeats e) : GroupFilterBasis G where
  sets := {U | ∃ A ∈ hyperfilter ℕ, ∃ k, U = T.basic A k}
  nonempty := ⟨_, Ici 0, large_tail 0, 0, rfl⟩
  inter_sets := by
    rintro _ _ ⟨A, hA, k, rfl⟩ ⟨B, hB, l, rfl⟩
    exact ⟨_, ⟨A ∩ B, large_inter hA hB, max k l, rfl⟩,
      Set.subset_inter (T.basic_mono inter_subset_left (le_max_left _ _))
        (T.basic_mono inter_subset_right (le_max_right _ _))⟩
  one' := by
    rintro _ ⟨A, _, k, rfl⟩
    exact T.one_basic A k
  mul' := by
    rintro _ ⟨A, hA, k, rfl⟩
    refine ⟨_, ⟨A, hA, k+1, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact T.mul_basic hx hy
  inv' := by
    rintro _ ⟨A, hA, k, rfl⟩
    exact ⟨_, ⟨A, hA, k+1, rfl⟩, fun _ hx => T.inv_basic hx⟩
  conj' := by
    rintro x _ ⟨A, hA, k, rfl⟩
    obtain ⟨l, hl, rfl⟩ := he x k
    exact ⟨_, ⟨A, hA, l+1, rfl⟩, fun _ hy =>
      T.basic_mono (Subset.refl A) hl (T.conj_basic hy)⟩

theorem hausdorff (he : Repeats e) : @T2Space G (T.basis he).topology := by
  letI := (T.basis he).topology
  apply t2Space_iff_nhds.mpr
  intro x y hxy
  let i := T.height (x⁻¹ * y) - 1
  let A := ({i} : Set ℕ)ᶜ
  have hA : A ∈ hyperfilter ℕ := (finite_singleton i).compl_mem_hyperfilter
  have hn (z : G) : (fun a => z * a) '' T.basic A 2 ∈ 𝓝 z :=
    ((T.basis he).nhds_hasBasis z).mem_iff.mpr ⟨_, ⟨A, hA, 2, rfl⟩, Subset.rfl⟩
  refine ⟨_, hn x, _, hn y, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, h⟩
  change y * v = x * u at h
  have heq : x⁻¹ * y = u * v⁻¹ := by
    have h1 : x⁻¹ * y * v = u := by rw [mul_assoc, h, inv_mul_cancel_left]
    exact (eq_mul_inv_iff_mul_eq).mpr h1
  have hm : x⁻¹ * y ∈ T.basic A 0 := by
    rw [heq]
    exact T.mul_basic (T.basic_mono (Subset.refl A) (by decide : 1 ≤ 2) hu) (T.inv_basic hv)
  exact T.detect hm (fun h' => hxy (inv_mul_eq_one.mp h')) (Set.mem_singleton i)

end Tower
end Protasov.Words
