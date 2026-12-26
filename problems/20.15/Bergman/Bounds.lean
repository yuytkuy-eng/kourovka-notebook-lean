import Bergman.Construction

/-!
General bounds and the equivalence for the two minima.
-/

noncomputable section
open Classical Cardinal
namespace Bergman
universe u
variable {I X G : Type u} [Group G]

/-- A product acts on the disjoint union of its factors by left translations. -/
def regular (F : X → Type) [∀ x, Group (F x)] (f : G →* (∀ x, F x)) :
    G →* Equiv.Perm (Σ i, ULift.{u} (F i)) where
  toFun g := {
    toFun p := ⟨p.1, ⟨f g p.1 * p.2.down⟩⟩
    invFun p := ⟨p.1, ⟨(f g p.1)⁻¹ * p.2.down⟩⟩
    left_inv := by rintro ⟨i, ⟨z⟩⟩; simp
    right_inv := by rintro ⟨i, ⟨z⟩⟩; simp }
  map_one' := by
    apply Equiv.ext
    rintro ⟨i, ⟨z⟩⟩
    simp
  map_mul' := by
    intro a b
    apply Equiv.ext
    rintro ⟨i, ⟨z⟩⟩
    simp [mul_assoc]

theorem regular_injective (F : X → Type) [∀ x, Group (F x)]
    (f : G →* (∀ x, F x)) (hf : Function.Injective f) :
    Function.Injective (regular F f) := by
  intro a b he
  apply hf
  funext i
  have h := DFunLike.congr_fun he ⟨i, ⟨1⟩⟩
  change (⟨i, ⟨f a i * 1⟩⟩ : Σ j, ULift.{u} (F j)) = ⟨i, ⟨f b i * 1⟩⟩ at h
  simpa using h

theorem Degrees.first_le_second [Infinite I] (d : Degrees G I X) : #I ≤ #X := by
  obtain ⟨F, m, fin, f, hf⟩ := d.factors
  have le := d.min_action (regular F f) (regular_injective F f hf)
  haveI : Infinite X := by
    refine ⟨fun h => ?_⟩
    letI : Finite X := h
    exact not_lt_of_ge ((aleph0_le_mk I).trans le) mk_lt_aleph0
  exact le.trans (finite_sum_bound (fun i : X => ULift.{u} (F i)))

/-- Retain one coordinate for each nonidentity element. -/
theorem Degrees.second_le_size [Nonempty X] (d : Degrees G I X) : #X ≤ #G := by
  obtain ⟨F, m, fin, f, hf⟩ := d.factors
  have pick (g : G) : ∃ x : X, f g x = 1 → g = 1 := by
    by_contra! h
    exact (h (Classical.arbitrary X)).2
      (hf ((funext fun x => (h x).1 : f g = 1).trans f.map_one.symm))
  choose i hi using pick
  let q : G →* (∀ g, F (i g)) := Pi.monoidHom (f := fun g => F (i g))
    fun g => (Pi.evalMonoidHom F (i g)).comp f
  apply d.min_factors _ q
  intro a b he
  have h : q (a * b⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
  exact mul_inv_eq_one.mp (hi _ (congrFun h (a * b⁻¹)))

theorem Degrees.size_bound [Infinite I] (d : Degrees G I X) : #G ≤ 2 ^ #I := by
  obtain ⟨p, hp⟩ := d.action
  let graph (g : G) : Set (I × I) := {z | p g z.1 = z.2}
  have inj : Function.Injective graph := by
    intro g h he
    apply hp
    apply Equiv.ext
    intro x
    have hx : (x, p g x) ∈ graph g := rfl
    rw [he] at hx
    exact Eq.symm hx
  simpa only [mk_set, mk_prod, lift_id, mul_eq_self (aleph0_le_mk I)] using mk_le_of_injective inj

/-- Exact range of both minima, including the finite-index-set edge case. -/
theorem spectrum (I X : Type u) [Infinite I] :
    (∃ G : Type u, ∃ _ : Group G, Degrees G I X) ↔ #I ≤ #X ∧ #X ≤ 2 ^ #I := by
  constructor
  · rintro ⟨G, m, d⟩
    haveI : Infinite X := infinite_iff.mpr ((aleph0_le_mk I).trans d.first_le_second)
    exact ⟨d.first_le_second, d.second_le_size.trans d.size_bound⟩
  · rintro ⟨h₁, h₂⟩
    obtain ⟨G, m, d, _⟩ := realization I X h₁ h₂
    exact ⟨G, m, d⟩

end Bergman
