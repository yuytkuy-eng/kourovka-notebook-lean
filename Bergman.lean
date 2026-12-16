import Bergman.Enlarge

/-!
# Bergman, Kourovka Notebook 20.15

Every pair of infinite cardinals κ ≤ λ ≤ 2^κ occurs as the least degree
of a faithful permutation action and the least number of finite factors.
The order of the group can be prescribed between λ and 2^κ.
The endpoint λ = 2^κ answers 20.15 negatively for every infinite κ.
-/

noncomputable section
open Classical Cardinal
namespace Bergman
universe u v
/-- Sharp obstruction. The targets can be arbitrary finite groups. -/
theorem sharp (I : Type u) [Infinite I] :
    ∃ G : Type u, ∃ _ : Group G, ResiduallyFinite G ∧
      (∃ p : G →* Equiv.Perm I, Function.Injective p) ∧
      (∃ q : G →* (Set I → Heis (ZMod 3)), Function.Injective q) ∧
      (∀ {J : Type u} (F : J → Type v) [∀ j, Group (F j)] [∀ j, Finite (F j)]
        (f : G →* (∀ j, F j)), Function.Injective f → 2 ^ #I ≤ #J) := by
  let d := Function.Embedding.refl (Set I)
  have le : #I ≤ #(Set I) := by rw [mk_set]; exact (cantor _).le
  obtain ⟨q, hq⟩ := factor_upper d le (ZMod 3)
  refine ⟨Model d (ZMod 3), inferInstance, residual q hq, perm_upper d, ⟨q, hq⟩, ?_⟩
  intro J F _ _ f hf
  rw [← mk_set]
  exact factor_bound d F f hf

/-- Negative answer to the original question for every infinite permutation domain. -/
theorem kourovka_20_15 (I : Type u) [Infinite I] :
    ∃ G : Type u, ∃ _ : Group G, ResiduallyFinite G ∧
      (∃ p : G →* Equiv.Perm I, Function.Injective p) ∧
      ∀ F : I → Type v, ∀ [∀ i, Group (F i)] [∀ i, Finite (F i)],
        ∀ f : G →* (∀ i, F i), ¬Function.Injective f := by
  obtain ⟨G, m, rf, act, _, lower⟩ := sharp.{u,v} I
  refine ⟨G, m, rf, act, ?_⟩
  intro F _ _ f hf
  exact not_le_of_gt (cantor #I) (lower F f hf)

end Bergman
