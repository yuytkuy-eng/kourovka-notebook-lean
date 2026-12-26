import Protasov

open Protasov

#print HitsOpen
#print Expansive
#check kourovka_21_107
#print axioms kourovka_21_107
#check every_countable_abelian
#print axioms integer_counterexample
#print axioms every_countable_abelian
#print PointFinite
#check classification
#print axioms classification

-- Unfold both definitions to make the quantifiers independently inspectable.
example :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : TopologicalSpace G),
      Countable G ∧ Infinite G ∧ IsTopologicalAddGroup G ∧ T2Space G ∧
      (∃ D : ℕ → Set G, (∀ i, Dense (D i) ∧ (D i).Nonempty) ∧
        (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = Set.univ) ∧
      ¬ ∃ F : ℕ → Set G, (∀ n, (F n).Finite) ∧
        (Pairwise fun i j => Disjoint (F i) (F j)) ∧
        ∀ U : Set G, IsOpen U → U.Nonempty →
          ∃ m : ℕ, ∀ n > m, (F n ∩ U).Nonempty :=
  kourovka_21_107
