import MinimalRank

/-! Run `lake env lean Statement.lean` to inspect the definitions, mathematical
assumptions, theorem statements and kernel axiom dependencies. -/

-- Rank and the two finite-input assumptions.
#print MinimalRank.gen
#print MinimalRank.AtMost
#print MinimalRank.crit
#print MinimalRank.IsMinRank
#print MinimalRank.Stable
#print MinimalRank.FiniteResults

-- Additional hypothesis and definitions for the witness bounds.
#print MinimalRank.Diagonal
#print MinimalRank.Witness
#print MinimalRank.OptimalSize

-- Original four questions.
#check MinimalRank.of_fg_overgroup
#print axioms MinimalRank.of_fg_overgroup
#check MinimalRank.atMost_iff_rank
#print axioms MinimalRank.atMost_iff_rank
#check MinimalRank.minRank_exists
#print axioms MinimalRank.minRank_exists
#check MinimalRank.exact_rank
#print axioms MinimalRank.exact_rank
#check MinimalRank.greedy
#print axioms MinimalRank.greedy
#check MinimalRank.kourovka_20_11
#print axioms MinimalRank.kourovka_20_11

-- Optimal witnesses and passage to normal subgroups.
#check MinimalRank.infinite_index
#print axioms MinimalRank.infinite_index
#check MinimalRank.one_more
#print axioms MinimalRank.one_more
#check MinimalRank.sharp
#print axioms MinimalRank.sharp
#check MinimalRank.normal_transfer
#print axioms MinimalRank.normal_transfer
#check MinimalRank.restricted_sharp
#print axioms MinimalRank.restricted_sharp
