import Bergman.Patterns
import Mathlib.Data.ZMod.Basic

/-!
Every element is seen in a fixed three-coordinate finite group. Conversely,
the surviving central basis vectors in an arbitrary quotient are indexed
injectively by the images of the corresponding noncentral generators.
-/

noncomputable section
open Cardinal Classical
namespace Bergman
universe u v
variable {I X J : Type u} {R : Type} [CommRing R]

abbrev Heis (R : Type) [CommRing R] := Tri (AddMonoidHom.mul (R := R))

def entries (R : Type) [CommRing R] : Heis R ≃ R × R × R where
  toFun g := (g.a, g.b, g.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite R] : Finite (Heis R) := Finite.of_equiv _ (entries R).symm

theorem heis_card [Finite R] : Nat.card (Heis R) = Nat.card R ^ 3 := by
  rw [Nat.card_congr (entries R), Nat.card_prod, Nat.card_prod, pow_succ, sq, mul_assoc]

variable (e : X ↪ Set I)

def rowMap (j : Option I) : Model e R →* Heis R where
  toFun g := ⟨g.a j, 0, 0⟩
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp

def colMap (x : X) : Model e R →* Heis R where
  toFun g := ⟨weight e x g.a, g.b x, g.c x⟩
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp

/-- The whole model embeds in a power of the same finite group. -/
def coordinates : Model e R →* ((Option I ⊕ X) → Heis R) :=
  Pi.monoidHom (f := fun _ => Heis R) (Sum.elim (rowMap e) (colMap e))

theorem coordinates_injective : Function.Injective (coordinates (R := R) e) := by
  intro g h he
  refine Tri.ext (Finsupp.ext fun i => ?_) (Finsupp.ext fun x => ?_) (Finsupp.ext fun x => ?_)
  · exact congrArg Tri.a (congrFun he (.inl i))
  · exact congrArg Tri.b (congrFun he (.inr x))
  · exact congrArg Tri.c (congrFun he (.inr x))

def probe (R : Type) [CommRing R] (i : I) : Model e R :=
  Tri.left (diag e) (Finsupp.single (some i) 1)

def gen (R : Type) [CommRing R] (x : X) : Model e R :=
  Tri.right (diag e) (Finsupp.single x 1)

def mark (R : Type) [CommRing R] (x : X) : Model e R :=
  Tri.central (diag e) (Finsupp.single x 1)

theorem mark_ne [Nontrivial R] (x : X) : mark e R x ≠ 1 :=
  Tri.central_ne (Finsupp.single_ne_zero.mpr one_ne_zero)

theorem switch (i : I) (x : X) :
    gen e R x * probe e R i =
      probe e R i * gen e R x * (if i ∈ e x then mark e R x else 1) := by
  unfold gen probe mark
  rw [Tri.swap, diag_bit]
  by_cases hi : i ∈ e x <;> simp [hi, Tri.central_zero]

variable {H : Type v} [Group H]

/-- In any image where the mark survives, commutation reads each bit. -/
theorem read_bit (q : Model e R →* H) (x : X) (hx : q (mark e R x) ≠ 1) (i : I) :
    q (gen e R x) * q (probe e R i) = q (probe e R i) * q (gen e R x) ↔ i ∉ e x := by
  rw [← map_mul, switch, map_mul, map_mul]
  by_cases hi : i ∈ e x <;> simp [hi, hx]

theorem gen_injective_on_survivors (q : Model e R →* H) {x y : X}
    (hx : q (mark e R x) ≠ 1) (hy : q (mark e R y) ≠ 1)
    (h : q (gen e R x) = q (gen e R y)) : x = y := by
  apply e.injective
  ext i
  apply not_iff_not.mp
  rw [← read_bit e q x hx, ← read_bit e q y hy, h]

theorem finite_survivors [Finite H] (q : Model e R →* H) :
    {x | q (mark e R x) ≠ 1}.Finite := by
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective (fun x => q (gen e R x.val)) fun x y h =>
    Subtype.ext (gen_injective_on_survivors e q x.property y.property h)

/-- A union of finite fibres over an infinite index set. -/
theorem finite_sum_bound [Infinite J] (vis : J → Type u) [∀ j, Finite (vis j)] :
    #(Σ j, vis j) ≤ #J := by
  let encode (t : Σ i : J, vis i) : J × ℕ := (t.1, ((Finite.equivFin (vis t.1)) t.2).val)
  have enc : Function.Injective encode := by
    rintro ⟨i, x⟩ ⟨k, y⟩ h
    obtain rfl : i = k := congrArg Prod.fst h
    have eq : x = y := (Finite.equivFin (vis i)).injective (Fin.ext (congrArg Prod.snd h))
    rw [eq]
  have bound := mk_le_of_injective enc
  simpa only [mk_prod, mk_nat, lift_uzero, lift_aleph0,
    mul_aleph0_eq (aleph0_le_mk J)] using bound

/-- A separating family must have at least as many factors as labels.
The factors need not be isomorphic and may live in a different universe. -/
theorem factor_bound [Nontrivial R] [Infinite X] (F : J → Type v)
    [∀ j, Group (F j)] [∀ j, Finite (F j)]
    (f : Model e R →* (∀ j, F j)) (hf : Function.Injective f) : #X ≤ #J := by
  let q (j : J) := (Pi.evalMonoidHom F j).comp f
  have find (x : X) : ∃ j : J, q j (mark e R x) ≠ 1 := by
    by_contra! h
    apply mark_ne e (R := R) x
    apply hf
    rw [map_one]
    exact funext h
  choose j hj using find
  let vis (i : J) := {x | q i (mark e R x) ≠ 1}
  haveI fv (i : J) : Finite (vis i) := (finite_survivors e (q i)).to_subtype
  let tag (x : X) : Σ i : J, vis i := ⟨j x, x, hj x⟩
  have inj : Function.Injective tag := fun _ _ h =>
    congrArg (fun p : Σ i : J, vis i => p.2.val) h
  haveI : Infinite J := by
    refine ⟨fun h => ?_⟩
    letI : Finite J := h
    exact not_lt_of_ge (aleph0_le_mk X) (mk_lt_aleph0_iff.mpr (Finite.of_injective tag inj))
  exact (mk_le_of_injective inj).trans (finite_sum_bound (fun i : J => ↥(vis i)))

end Bergman
