import Chief741
open Chief741

#check theoremA
#check theoremB_explicit
#check kourovka741

#print axioms serial_iff
#print axioms hull_inside
#print axioms simple_quotient
#print axioms Tower.solve
#print axioms open_kernel
#print axioms theoremA_i
#print axioms theoremA_ii
#print axioms cyclic_quotients
#print axioms countable_serial_hull
#print axioms data_exists
#print axioms perfect_pair
#print axioms odd_of_unique_real
#print axioms LocallyOdd.extend
#print axioms unique_near
#print axioms Pointed.finite
#print axioms Pointed.rigid
#print axioms Pointed.ray_nonzero
#print axioms RealPath.exists_path
#print axioms Data.integral_exists
#print axioms Data.localBranch
#print axioms Data.finite_odd
#print axioms Data.countable_E
#print axioms Data.oddCoordinates
#print axioms theoremB
#print axioms theoremB_explicit
#print axioms theoremA_iii
#print axioms theoremA
#print axioms kourovka741

-- The dyadic first congruence subgroup is included.
example : SI (P 2 1) ∧ ¬ SN (P 2 1) := (kourovka741 2 (n := 1) le_rfl).2
