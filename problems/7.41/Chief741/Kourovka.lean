import Chief741.Results
import Chief741.Classes

namespace Chief741

variable {n : ℕ}

/-- Theorem B with minimality stated in the conclusion, unfolding the serial hull. -/
theorem theoremB_explicit (p : ℕ) [Fact p.Prime] (r : ℕ) (hn : 1 ≤ n) :
    ∃ a : Fin r → P p n, ∃ U : Subgroup (P p n), ∃ u : Fin r → U,
      (∀ i, (u i).val = a i) ∧ Serial U ∧
      (∀ V : Subgroup (P p n), Serial V → (∀ i, a i ∈ V) → U ≤ V) ∧
      Countable U ∧ Function.Surjective (fun f : U →* SU2 => f ∘ u) ∧
      Dense {b : Fin r → SU2 | ∃ f : U →* SU2, Function.Injective f ∧ f ∘ u = b} := by
  obtain ⟨a,s,c,e,d⟩ := theoremB p r hn
  refine ⟨a,T a,marks a,fun i => rfl,s,?_,c,e,d⟩
  intro V hV mem
  exact hull_min ((Subgroup.closure_le V).mpr (by rintro _ ⟨i,rfl⟩; exact mem i)) hV

/-- Negative answer to Kourovka Notebook Problem 7.41 in the terminology of the paper. -/
theorem kourovka741 (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    (∃ f : P p n →* ((Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p])), Function.Injective f) ∧
    SI (P p n) ∧ ¬ SN (P p n) :=
  ⟨linear p n,si hn,not_sn_of_Aiii (theoremA_iii p hn)⟩

end Chief741
