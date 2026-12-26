import MinimalRank.Sharp

/-!
# Preserving the family under passage to noncyclic normal subgroups

The transfer theorem uses only the diagonal bound. The optimal witness
size additionally uses the sharp bound from `MinimalRank.Sharp`.
Normality is expressed by conjugation in the ambient H.
-/

namespace MinimalRank

open Subgroup

variable {H : Type*} [Group H] {F N : Subgroup H} {r : ℕ}

/-- A noncyclic normal subgroup has the same minimum and the same minimizers. -/
theorem normal_transfer (J : Diagonal H) (h : IsMinRank F r)
    (sub : N ≤ F) (large : ¬AtMost N 1)
    (normal : ∀ g ∈ F, ∀ x ∈ N, g * x * g⁻¹ ∈ N) :
    IsMinRank N r ∧ crit N r = crit F r := by
  classical
  obtain ⟨U, hu, bu⟩ := h.attained
  obtain ⟨m, hm⟩ := minRank_exists (F := N) ⟨r, U, sub.trans hu, bu⟩
  have all : ∀ K ∈ crit N m, F ≤ K := by
    intro K hk g hg
    by_contra hbad
    have b := J K m (compressed hm hk) hk.2 g hbad
    have le : N ≤ K ⊓ K.comap (MulAut.conj g).toMonoidHom := by
      intro x hx
      refine ⟨hk.1 hx, ?_⟩
      change MulAut.conj g x ∈ K
      rw [MulAut.conj_apply]
      exact hk.1 (normal g hg x hx)
    haveI := atMost_one_iff.mp b
    exact large (atMost_one_iff.mpr (Subgroup.isCyclic_of_le le))
  obtain ⟨K, hk⟩ := hm.attained
  have eq : m = r := le_antisymm (hm.lower (sub.trans hu) bu) (h.lower (all K hk) hk.2)
  subst m
  exact ⟨hm, Set.Subset.antisymm (fun L hL => ⟨all L hL, hL.2⟩)
    (fun _ hL => ⟨sub.trans hL.1, hL.2⟩)⟩

/-- An r+1 element witness can be chosen inside any noncyclic proper
normal subgroup of F, and no smaller witness inside that N can work. -/
theorem restricted_sharp [IsMulTorsionFree H] (T : FiniteResults H) (J : Diagonal H)
    (h : IsMinRank F r) (sub : N < F) (large : ¬AtMost N 1)
    (normal : ∀ g ∈ F, ∀ x ∈ N, g * x * g⁻¹ ∈ N) :
    (∃ s : Finset H, gen s ≤ N ∧ Witness F r s ∧ s.card = r + 1) ∧
      ∀ t : Finset H, gen t ≤ N → Witness F r t → r + 1 ≤ t.card := by
  obtain ⟨hm, he⟩ := normal_transfer J h sub.le large normal
  have hn : ¬AtMost N r := by
    intro bn
    have mem : N ∈ crit N r := ⟨le_rfl, bn⟩
    rw [he] at mem
    exact (not_le_of_gt sub) mem.1
  obtain ⟨⟨s, hw, hc⟩, bound⟩ := exact_large T J hm hn
  refine ⟨⟨s, hw.inside, ⟨hw.inside.trans sub.le, hw.minimum, hw.same.trans he⟩, hc⟩, ?_⟩
  exact fun t ht ht' => bound t ⟨ht, ht'.minimum, ht'.same.trans he.symm⟩

end MinimalRank
