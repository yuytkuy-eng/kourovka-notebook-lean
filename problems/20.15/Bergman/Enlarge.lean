import Bergman.Bounds

/-!
The order of the group can be prescribed independently within the
necessary bounds. We adjoin a central elementary abelian group, reusing
the finite-pattern maps to separate it with at most #I finite factors.
-/
noncomputable section
open Classical Cardinal
namespace Bergman
universe u
variable {I X Y G A : Type u} [Group G] [Group A]

private abbrev H := Heis (ZMod 3)
private abbrev Extra (Y : Type u) := Multiplicative (Col Y (ZMod 3))

private def observe (e : Y ↪ Set I) : Extra Y →* (Pattern I → H) where
  toFun v t := ⟨0, 0, test e t v.toAdd⟩
  map_one' := by
    funext t
    change (⟨0, 0, test e t 0⟩ : H) = 1
    rw [map_zero]
    rfl
  map_mul' v w := by
    funext t
    apply Tri.ext
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · change test e t (v.toAdd + w.toAdd) = test e t _ + test e t _ + (0 : ZMod 3) * 0
      rw [map_add, zero_mul, add_zero]

private theorem observe_injective [Nonempty I] (e : Y ↪ Set I) :
    Function.Injective (observe e) := by
  intro a b h
  apply Multiplicative.toAdd.injective
  exact test_separates e _ _ fun t => congrArg Tri.c (congrFun h t)

private theorem extra_size (Y : Type u) [Infinite Y] : #(Extra Y) = #Y := by
  have hr : lift.{u} #(ZMod 3) ≤ #Y :=
    (lift_lt_aleph0.mpr (mk_lt_aleph0 (α := ZMod 3))).le.trans (aleph0_le_mk Y)
  rw [mk_congr (Multiplicative.toAdd (α := Col Y (ZMod 3)))]
  simp only [Col, mk_finsupp_lift_of_infinite, lift_uzero, max_eq_left hr]

private theorem prod_action [Infinite I] {T : Type u} (ht : #T ≤ #I)
    (p : G →* Equiv.Perm I) (hp : Function.Injective p)
    (a : A →* Equiv.Perm T) (ha : Function.Injective a) :
    ∃ q : G × A →* Equiv.Perm I, Function.Injective q := by
  let f : G × A →* Equiv.Perm (I ⊕ T) :=
    (Equiv.Perm.sumCongrHom I T).comp (p.prodMap a)
  have inj : Function.Injective f := by
    intro g k h
    apply Prod.ext
    · apply hp
      exact Equiv.ext fun i => Sum.inl.inj (DFunLike.congr_fun h (.inl i))
    · apply ha
      exact Equiv.ext fun t => Sum.inr.inj (DFunLike.congr_fun h (.inr t))
  have size : #(I ⊕ T) = #I := by
    rw [mk_sum, lift_id, lift_id, add_eq_left (aleph0_le_mk I) ht]
  exact transport f inj (Cardinal.eq.mp size).some

private theorem join_maps [Infinite X] {T : Type u} (ht : #T ≤ #X)
    (p : G →* (X → H)) (hp : Function.Injective p)
    (a : A →* (T → H)) (ha : Function.Injective a) :
    ∃ q : G × A →* (X → H), Function.Injective q := by
  have size : #(X ⊕ T) = #X := by
    rw [mk_sum, lift_id, lift_id, add_eq_left (aleph0_le_mk X) ht]
  obtain ⟨b⟩ := Cardinal.eq.mp size
  let q : G × A →* (X → H) := {
    toFun := fun g x => Sum.elim (p g.1) (a g.2) (b.symm x)
    map_one' := by
      funext x
      cases h : b.symm x <;> simp
    map_mul' := by
      intro g k
      funext x
      cases h : b.symm x <;> simp [h] }
  refine ⟨q, ?_⟩
  intro g k h
  have eq (z : X ⊕ T) :
      Sum.elim (p g.1) (a g.2) z = Sum.elim (p k.1) (a k.2) z := by
    simpa [q] using congrFun h (b z)
  exact Prod.ext (hp (funext fun x => eq (.inl x))) (ha (funext fun t => eq (.inr t)))

private theorem enlarged_degrees (d : Degrees G I X)
    (h : ∃ p : G × A →* Equiv.Perm I, Function.Injective p)
    (q : G × A →* (X → H)) (hq : Function.Injective q) : Degrees (G × A) I X := by
  have inj : Function.Injective (MonoidHom.inl G A) := fun _ _ he => congrArg Prod.fst he
  refine ⟨h, fun p hp => d.min_action (p.comp (MonoidHom.inl G A)) (hp.comp inj),
    ⟨fun _ => H, fun _ => inferInstance, fun _ => inferInstance, q, hq⟩, ?_⟩
  intro J F _ _ f hf
  exact d.min_factors F (f.comp (MonoidHom.inl G A)) (hf.comp inj)

private theorem inherited (noncomm : ∃ x y : G, x * y ≠ y * x)
    (q : G × A →* (X → H)) (hq : Function.Injective q) : ClassTwoExpThree (G × A) := by
  obtain ⟨x, y, he⟩ := noncomm
  refine ⟨⟨(x, 1), (y, 1), fun h => he (congrArg Prod.fst h)⟩, ?_, ?_⟩
  · intro g k z
    apply hq
    funext i
    simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, Tri.commutator,
      Tri.central_commutes]
  · intro g
    apply hq
    rw [map_pow, map_one]
    exact funext fun i => heis_cube (q g i)

/-- All admissible triples are realized inside powers of the 27-element group. -/
theorem triple_realization (I X Y : Type u) [Infinite I]
    (h₁ : #I ≤ #X) (h₂ : #X ≤ #Y) (h₃ : #Y ≤ 2 ^ #I) :
    ∃ G : Type u, ∃ _ : Group G, Degrees G I X ∧ ResiduallyFinite G ∧ #G = #Y ∧
      ClassTwoExpThree G ∧ ∃ q : G →* (X → Heis (ZMod 3)), Function.Injective q := by
  obtain ⟨K, m, d, _, hk, cl, p, hp⟩ := realization I X h₁ (h₂.trans h₃)
  haveI : Infinite X := infinite_iff.mpr ((aleph0_le_mk I).trans h₁)
  haveI : Infinite Y := infinite_iff.mpr ((aleph0_le_mk X).trans h₂)
  obtain ⟨e, _⟩ := labels I Y (h₁.trans h₂) h₃
  have ht : #(Pattern I) = #I := by
    simp only [Pattern, mk_prod, lift_id, mk_finset_of_infinite, mul_eq_self (aleph0_le_mk I)]
  haveI : Infinite (Pattern I) := infinite_iff.mpr (ht.symm ▸ aleph0_le_mk I)
  obtain ⟨q, hq⟩ := join_maps (ht.le.trans h₁) p hp (observe e) (observe_injective e)
  obtain ⟨a, ha⟩ := d.action
  let F := fun _ : Pattern I => H
  have hb := (finite_sum_bound (fun i : Pattern I => ULift.{u} (F i))).trans ht.le
  have act := prod_action hb a ha (regular F (observe e))
    (regular_injective F (observe e) (observe_injective e))
  refine ⟨K × Extra Y, inferInstance, enlarged_degrees d act q hq, residual q hq, ?_,
    inherited cl.1 q hq, q, hq⟩
  rw [mk_prod, lift_id, lift_id, hk, extra_size, mul_eq_right (aleph0_le_mk Y) h₂ (mk_ne_zero X)]

theorem triple_spectrum (I X Y : Type u) [Infinite I] :
    (∃ G : Type u, ∃ _ : Group G, Degrees G I X ∧ #G = #Y) ↔
      #I ≤ #X ∧ #X ≤ #Y ∧ #Y ≤ 2 ^ #I := by
  constructor
  · rintro ⟨G, m, d, h⟩
    haveI : Infinite X := infinite_iff.mpr ((aleph0_le_mk I).trans d.first_le_second)
    rw [← h]
    exact ⟨d.first_le_second, d.second_le_size, d.size_bound⟩
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨G, m, d, _, h, _⟩ := triple_realization I X Y h₁ h₂ h₃
    exact ⟨G, m, d, h⟩
end Bergman
