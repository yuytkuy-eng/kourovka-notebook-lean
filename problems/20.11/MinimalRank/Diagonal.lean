import MinimalRank.Core
import Mathlib.Algebra.Group.Torsion
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.CosetCover

/-!
# Excluding the unwanted minimum-rank overgroups

The extra hypothesis `Diagonal` is only needed beyond the four questions.
The coset-covering lemma of B. H. Neumann is supplied by mathlib.
-/

namespace MinimalRank

open Subgroup
open scoped Pointwise

variable {H : Type*} [Group H] {F K D : Subgroup H} {r : ℕ}

theorem atMost_zero_iff : AtMost K 0 ↔ K = ⊥ := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    simp [he, gen]
  · rintro rfl
    exact ⟨∅, le_rfl, by simp [gen]⟩

theorem atMost_one_iff : AtMost K 1 ↔ IsCyclic K := by
  classical
  rw [Subgroup.isCyclic_iff_exists_zpowers_eq_top]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rcases Nat.eq_zero_or_pos s.card with hz | hp
    · refine ⟨1, ?_⟩
      simp [zpowers_eq_closure, gen, Finset.card_eq_zero.mp hz]
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hs hp)
    exact ⟨x, by simp [gen, zpowers_eq_closure]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨{x}, le_rfl, by simp [gen, zpowers_eq_closure]⟩

theorem noncyclic (h : IsMinRank F r) (hF : ¬AtMost F r) : ¬AtMost F 1 := by
  intro bound
  apply hF
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst r
    obtain ⟨K, hk, hK⟩ := h.attained
    exact atMost_zero_iff.mpr (le_bot_iff.mp (hk.trans (atMost_zero_iff.mp hK).le))
  · obtain ⟨s, hs, he⟩ := bound
    exact ⟨s, hs.trans hr, he⟩

theorem min_one (hd : AtMost D 1) {x : H} (hx : x ∈ D) (hn : x ≠ 1) :
    IsMinRank D 1 := by
  refine ⟨⟨D, le_rfl, hd⟩, ?_⟩
  intro K m hsub hK
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    have he : K = ⊥ := atMost_zero_iff.mp hK
    exact (hn (Subgroup.mem_bot.mp (he ▸ hsub hx : x ∈ (⊥ : Subgroup H)))).elim
  · exact hm

/-- For a compressed K and g outside K, the subgroup K ∩ g⁻¹Kg is cyclic.
In Jaikin-Zapirain, Corollary 3.13, take the test subgroup to be K itself.
The identity double coset contributes the entire reduced rank of K. -/
def Diagonal (H : Type*) [Group H] : Prop :=
  ∀ (K : Subgroup H) (r : ℕ), IsMinRank K r → AtMost K r →
    ∀ g ∉ K, AtMost (K ⊓ K.comap (MulAut.conj g).toMonoidHom) 1

/-- If a nontrivial cyclic D contains a positive power of x, then x lies in
the greatest rank-one overgroup of D. This uses only the finite-input theorem. -/
theorem root_mem (T : FiniteResults H) (hd : AtMost D 1)
    (hu : IsGreatest (crit D 1) K) {x : H} {n : ℕ}
    (hne : x ^ n ≠ 1) (hx : x ^ n ∈ D) : x ∈ K := by
  classical
  let s : Finset H := {x ^ n}
  have hs : gen s ≤ D := gen_le.mpr (by simpa [s] using hx)
  have hsx : gen s ≤ zpowers x :=
    gen_le.mpr (by simp [s])
  have h1 : AtMost (gen s) 1 := ⟨s, by simp [s], rfl⟩
  have hm := min_one h1 (gen_mem (s := s) (x := x ^ n) (by simp [s])) hne
  have hx1 : AtMost (zpowers x) 1 :=
    ⟨{x}, le_rfl, by simp [gen, zpowers_eq_closure]⟩
  have hj : D ⊔ zpowers x ∈ crit (gen s) 1 :=
    (T.stable s hm).join ⟨hs, hd⟩ ⟨hsx, hx1⟩
  have hle : D ⊔ zpowers x ≤ K := hu.2 ⟨le_sup_left, hj.2⟩
  exact (zpowers_le.mp (le_sup_right.trans hle))

/-- If a cyclic subgroup contains a positive power of each element of F,
then F is cyclic under the stated finite-input and power-map hypotheses. -/
theorem cyclic_of_powers [IsMulTorsionFree H] (T : FiniteResults H) (hd : AtMost D 1)
    (powers : ∀ x ∈ F, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ D) : AtMost F 1 := by
  have hnt : ∀ {x : H} {n : ℕ}, 0 < n → x ≠ 1 → x ^ n ≠ 1 := by
    intro x n hn hx he
    apply hx
    exact (pow_left_inj hn.ne').mp (he.trans (one_pow n).symm)
  by_cases hF : F = ⊥
  · subst F
    exact ⟨∅, Nat.zero_le _, by simp [gen]⟩
  rw [Subgroup.eq_bot_iff_forall] at hF
  push_neg at hF
  obtain ⟨a, ha, ha1⟩ := hF
  obtain ⟨m, hm, hma⟩ := powers a ha
  obtain ⟨U, hu⟩ := finite_greatest T (min_one hd hma (hnt hm ha1)) hd
  have hsub : F ≤ U := by
    intro x hx
    by_cases hx1 : x = 1
    · exact hx1.symm ▸ U.one_mem
    obtain ⟨n, hn, hnx⟩ := powers x hx
    exact root_mem T hd hu (hnt hn hx1) hnx
  haveI : IsCyclic U := atMost_one_iff.mp hu.1.2
  exact atMost_one_iff.mpr (Subgroup.isCyclic_of_le hsub)

/-- A rank minimizer missing part of F has infinite relative index in F
when F is noncyclic. Works for arbitrary F, including infinite rank. -/
theorem infinite_index [IsMulTorsionFree H] (T : FiniteResults H) (J : Diagonal H)
    (hF : ¬AtMost F 1) (hK : IsMinRank K r) (bound : AtMost K r)
    (bad : ¬F ≤ K) : ¬(K.subgroupOf F).FiniteIndex := by
  classical
  intro hfin
  have hi : K.relindex F ≠ 0 := hfin.index_ne_zero
  have hg : ∃ g ∈ F, g ∉ K := by
    by_contra! h
    exact bad (fun {g} hgf => h g hgf)
  obtain ⟨g, hgF, hgK⟩ := hg
  apply hF
  apply cyclic_of_powers T (J K r hK bound g hgK)
  intro x hx
  have hy : MulAut.conj g x ∈ F := by
    rw [MulAut.conj_apply]
    exact F.mul_mem (F.mul_mem hgF hx) (F.inv_mem hgF)
  obtain ⟨m, hm, _, hmx⟩ := exists_pow_mem_of_relindex_ne_zero hi hx
  obtain ⟨n, hn, _, hny⟩ := exists_pow_mem_of_relindex_ne_zero hi hy
  refine ⟨m * n, Nat.mul_pos hm hn, ?_, ?_⟩
  · rw [pow_mul]
    exact K.pow_mem hmx.1 n
  · change MulAut.conj g (x ^ (m * n)) ∈ K
    rw [map_pow, Nat.mul_comm, pow_mul]
    exact K.pow_mem hny.1 m

/-- Avoid finitely many subgroups simultaneously, by B. H. Neumann's lemma. -/
theorem avoid {B : Set (Subgroup H)} (fin : B.Finite)
    (h : ∀ K ∈ B, ¬(K.subgroupOf F).FiniteIndex) : ∃ x ∈ F, ∀ K ∈ B, x ∉ K := by
  classical
  by_contra! hall
  have cover :
      ⋃ K ∈ fin.toFinset, (1 : F) • (↑(K.subgroupOf F) : Set F) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨K, hK, hx⟩ := hall (x : H) x.property
    refine Set.mem_iUnion.mpr ⟨K, Set.mem_iUnion.mpr ⟨fin.mem_toFinset.mpr hK, ?_⟩⟩
    rw [one_smul]
    exact hx
  obtain ⟨K, hk, hf⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover
    (H := fun K : Subgroup H => K.subgroupOf F) (g := fun _ => (1 : F)) cover
  exact h K (fin.mem_toFinset.mp hk) hf

end MinimalRank
