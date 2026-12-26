import MinimalRank.Normal

/-!
# Kourovka Notebook 20.11 — minimum-rank overgroups

* `of_fg_overgroup` starts with the existence assumption in the problem.
* `kourovka_20_11` lists all four conclusions for a specified minimum rank.
* `sharp` and `restricted_sharp` give optimal witness sizes.

The free-group results used in this reduction are explicit hypotheses.
Import `MinimalRank.Core` alone for the four original questions.
-/

namespace MinimalRank

variable {H : Type*} [Group H] {F : Subgroup H}

/-- Starting from any finitely generated overgroup of F, recover the minimum
rank and the finite family closed under joins and meets, with both extrema. -/
theorem of_fg_overgroup (T : FiniteResults H)
    (h : ∃ K : Subgroup H, F ≤ K ∧ Group.FG K) :
    ∃ r, IsMinRank F r ∧ (crit F r).Finite ∧ Stable (crit F r) ∧
      (∃ U, IsGreatest (crit F r) U) ∧ (∃ D, IsLeast (crit F r) D) := by
  obtain ⟨K, hFK, hfg⟩ := h
  have bound := (atMost_iff_rank K (Group.rank K)).mpr ⟨hfg, le_rfl⟩
  obtain ⟨r, hr⟩ := minRank_exists (F := F) ⟨_, K, hFK, bound⟩
  obtain ⟨fin, st⟩ := restrict_family T hr
  exact ⟨r, hr, fin, st, extrema fin hr.attained st⟩

end MinimalRank
