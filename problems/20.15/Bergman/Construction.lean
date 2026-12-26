import Bergman.Degrees

/-!
Realization over the field with three elements. One fixed group of order 27
suffices for all the finite factors, independent of the two cardinals.
-/

noncomputable section
namespace Bergman
open Cardinal

universe u
variable {I X : Type u} (e : X ↪ Set I)

theorem heis27 : Nat.card (Heis (ZMod 3)) = 27 := by
  rw [heis_card, Nat.card_eq_fintype_card, ZMod.card]
  rfl

private theorem three_sum (x : ZMod 3) : x + x + x = 0 := by
  have h : ((2 : ZMod 3) + 1) = 0 := by decide
  rw [← two_mul, ← add_one_mul, h, zero_mul]

theorem heis_cube (g : Heis (ZMod 3)) : g ^ 3 = 1 := by
  rw [pow_succ, sq]
  apply Tri.ext
  · exact three_sum g.a
  · exact three_sum g.b
  · simp only [Tri.mul_c, Tri.mul_b, AddMonoidHom.mul_apply, mul_add, Tri.one_c]
    calc
      _ = (g.c + g.c + g.c) + (g.a * g.b + g.a * g.b + g.a * g.b) := by abel
      _ = _ := by rw [three_sum, three_sum, add_zero]

theorem model_cube (g : Model e (ZMod 3)) : g ^ 3 = 1 := by
  apply coordinates_injective e
  rw [map_pow, map_one]
  funext i
  exact heis_cube (coordinates e g i)

theorem model_noncomm [Nonempty X] (R : Type) [CommRing R] [Nontrivial R] :
    ∃ g h : Model e R, g * h ≠ h * g := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨gen e R x, Tri.left (diag e) (Finsupp.single none 1), ?_⟩
  unfold gen
  rw [Tri.swap, diag_unit, Ne, _root_.mul_eq_left]
  exact mark_ne e x

theorem model_size [Infinite I] [Infinite X] (h : #I ≤ #X) (R : Type)
    [CommRing R] [Finite R] [Nontrivial R] : #(Model e R) = #X := by
  let a : Model e R ≃ Row I R × Col X R × Col X R :=
    ⟨fun g => (g.a, g.b, g.c), fun p => ⟨p.1, p.2.1, p.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hi := aleph0_le_mk I
  have hx := aleph0_le_mk X
  have hr : lift.{u} #R ≤ #I := (lift_lt_aleph0.mpr (mk_lt_aleph0 (α := R))).le.trans hi
  rw [mk_congr a]
  simp only [Row, Col, mk_prod, lift_id, mk_finsupp_lift_of_infinite, lift_uzero, mk_option,
    add_eq_left hi (one_le_aleph0.trans hi), max_eq_left hr, max_eq_left (hr.trans h),
    mul_eq_self hx, mul_eq_right hx h (mk_ne_zero I)]

/-- Reindex the fixed finite factors by X alone. -/
theorem factor_upper [Infinite I] (h : #I ≤ #X) (R : Type) [CommRing R] :
    ∃ q : Model e R →* (X → Heis R), Function.Injective q := by
  obtain ⟨a⟩ := Cardinal.eq.mp (coordinate_size I X h)
  let q : Model e R →* (X → Heis R) :=
    Pi.monoidHom (f := fun _ => Heis R) fun x =>
      (Pi.evalMonoidHom (fun _ : Option I ⊕ X => Heis R) (a.symm x)).comp (coordinates e)
  refine ⟨q, ?_⟩
  intro g k he
  apply coordinates_injective e
  funext j
  have eq : coordinates e g (a.symm (a j)) = coordinates e k (a.symm (a j)) := congrFun he (a j)
  simpa using eq

/-- A homomorphism to a finite group detecting each individual nonidentity element. -/
def ResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ F : Type, ∃ _ : Group F, Finite F ∧ ∃ q : G →* F, q g ≠ 1

theorem residual {G : Type*} [Group G] {H : Type} [Group H] [Finite H] {J : Type*}
    (p : G →* (J → H)) (hp : Function.Injective p) : ResiduallyFinite G := by
  intro g hg
  have hn : ∃ j : J, p g j ≠ 1 := by
    by_contra! h
    exact hg (hp ((funext h : p g = 1).trans p.map_one.symm))
  obtain ⟨j, hj⟩ := hn
  exact ⟨H, inferInstance, inferInstance, (Pi.evalMonoidHom (fun _ => H) j).comp p, hj⟩

/-- The cardinalities of I and X are the two minima, respectively. -/
structure Degrees (G : Type u) [Group G] (I X : Type u) : Prop where
  action : ∃ p : G →* Equiv.Perm I, Function.Injective p
  min_action : ∀ {Ω : Type u} (p : G →* Equiv.Perm Ω), Function.Injective p → #I ≤ #Ω
  factors : ∃ F : X → Type, ∃ _ : ∀ x, Group (F x), (∀ x, Finite (F x)) ∧
    ∃ q : G →* (∀ x, F x), Function.Injective q
  min_factors : ∀ {J : Type u} (F : J → Type) [∀ j, Group (F j)] [∀ j, Finite (F j)]
    (q : G →* (∀ j, F j)), Function.Injective q → #X ≤ #J

/-- Nonabelian, all commutators central, and every cube trivial. -/
def ClassTwoExpThree (G : Type*) [Group G] : Prop :=
  (∃ x y : G, x * y ≠ y * x) ∧
  (∀ x y z : G, x * y * x⁻¹ * y⁻¹ * z = z * (x * y * x⁻¹ * y⁻¹)) ∧
  ∀ x : G, x ^ 3 = 1

theorem realization (I X : Type u) [Infinite I] (h₁ : #I ≤ #X) (h₂ : #X ≤ 2 ^ #I) :
    ∃ G : Type u, ∃ _ : Group G, Degrees G I X ∧ ResiduallyFinite G ∧ #G = #X ∧
      ClassTwoExpThree G ∧ ∃ q : G →* (X → Heis (ZMod 3)), Function.Injective q := by
  haveI : Infinite X := infinite_iff.mpr ((aleph0_le_mk I).trans h₁)
  obtain ⟨d, hd⟩ := labels I X h₁ h₂
  obtain ⟨q, hq⟩ := factor_upper d h₁ (ZMod 3)
  refine ⟨Model d (ZMod 3), inferInstance, ?_, residual q hq, model_size d h₁ _,
    ⟨model_noncomm d _, ?_, model_cube d⟩, q, hq⟩
  · refine ⟨perm_upper d, fun p hp => perm_lower d hd p hp,
      ⟨fun _ => Heis (ZMod 3), fun _ => inferInstance, fun _ => inferInstance, q, hq⟩, ?_⟩
    intro J F _ _ f hf
    exact factor_bound d F f hf
  · intro x y z
    rw [Tri.commutator, Tri.central_commutes]

end Bergman
