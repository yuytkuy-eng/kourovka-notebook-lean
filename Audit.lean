import KourovkaNotebook

/-! Inspect the main statements and their axioms in the combined environment.
For the individual checks, see each problem's Audit.lean. -/

#check Chief741.kourovka741
#print axioms Chief741.kourovka741

#check K1926.kourovka_19_26
#print axioms K1926.kourovka_19_26

#check Equalizer.kourovka_20_8
#print axioms Equalizer.kourovka_20_8

-- The reduction takes the finite-generation results as an explicit hypothesis.
#check MinimalRank.of_fg_overgroup
#print axioms MinimalRank.of_fg_overgroup

#check Bergman.kourovka_20_15
#print axioms Bergman.kourovka_20_15

#check K2198.kourovka_21_98
#print axioms K2198.kourovka_21_98

#check Protasov.kourovka_21_107
#print axioms Protasov.kourovka_21_107
