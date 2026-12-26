import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Abel

/-!
A two-step group with a bilinear cross-term. Each finite pattern defines
one permutation representation. Their disjoint union will be faithful.
-/
noncomputable section
namespace Bergman

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The two copies of B give the noncentral and central coordinates. -/
@[ext] structure Tri (D : A →+ B →+ B) where
  a : A
  b : B
  c : B

namespace Tri
variable {D : A →+ B →+ B}

instance : One (Tri D) := ⟨⟨0, 0, 0⟩⟩
instance : Mul (Tri D) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + D y.a x.b⟩⟩
instance : Inv (Tri D) :=
  ⟨fun x => ⟨-x.a, -x.b, -x.c + D x.a x.b⟩⟩

@[simp] theorem mul_a (x y : Tri D) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : Tri D) : (x * y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : Tri D) : (x * y).c = x.c + y.c + D y.a x.b := rfl
@[simp] theorem one_a : (1 : Tri D).a = 0 := rfl
@[simp] theorem one_b : (1 : Tri D).b = 0 := rfl
@[simp] theorem one_c : (1 : Tri D).c = 0 := rfl
@[simp] theorem inv_a (x : Tri D) : x⁻¹.a = -x.a := rfl
@[simp] theorem inv_b (x : Tri D) : x⁻¹.b = -x.b := rfl
@[simp] theorem inv_c (x : Tri D) : x⁻¹.c = -x.c + D x.a x.b := rfl

instance : Group (Tri D) where
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> abel
  inv_mul_cancel x := by ext <;> simp

def left (D : A →+ B →+ B) (u : A) : Tri D := ⟨u, 0, 0⟩
def right (D : A →+ B →+ B) (v : B) : Tri D := ⟨0, v, 0⟩
def central (D : A →+ B →+ B) (w : B) : Tri D := ⟨0, 0, w⟩

theorem swap (u : A) (v : B) :
    right D v * left D u = left D u * right D v * central D (D u v) := by
  ext <;> simp [left, right, central]

theorem central_zero : central D 0 = 1 := rfl

theorem central_ne {w : B} (hw : w ≠ 0) : central D w ≠ 1 :=
  fun h => hw (congrArg Tri.c h)

theorem commutator (x y : Tri D) :
    x * y * x⁻¹ * y⁻¹ = central D (D y.a x.b - D x.a y.b) := by
  have h : x * y = central D (D y.a x.b - D x.a y.b) * (y * x) := by
    ext <;> simp [central] <;> abel
  rw [h, mul_assoc _ (y * x) _, mul_inv_cancel_right, mul_inv_cancel_right]

theorem central_commutes (x : Tri D) (w : B) :
    central D w * x = x * central D w := by
  ext <;> simp [central, add_comm]

variable {T R : Type*} [AddCommGroup R]

/-- Pattern t is fixed, the second coordinate translates by a, and
the last one records the tested value of c + D(u,b). -/
def move (L : T → B →+ R) (g : Tri D) (p : T × A × R) : T × A × R :=
  (p.1, p.2.1 + g.a, p.2.2 + L p.1 (g.c + D p.2.1 g.b))

theorem move_one (L : T → B →+ R) (p : T × A × R) :
    move L (1 : Tri D) p = p := by
  change (p.1, p.2.1 + 0, p.2.2 + L p.1 (0 + D p.2.1 0)) = p
  simp

theorem move_mul (L : T → B →+ R) (g h : Tri D) (p : T × A × R) :
    move L (g * h) p = move L g (move L h p) := by
  simp only [move, mul_a, mul_b, mul_c, map_add, AddMonoidHom.add_apply,
    Prod.mk.injEq, true_and]
  constructor <;> abel

def represent (D : A →+ B →+ B) (L : T → B →+ R) :
    Tri D →* Equiv.Perm (T × A × R) where
  toFun g := {
    toFun := move L g
    invFun := move L g⁻¹
    left_inv := fun p => by rw [← move_mul, inv_mul_cancel, move_one]
    right_inv := fun p => by rw [← move_mul, mul_inv_cancel, move_one] }
  map_one' := Equiv.ext (move_one L)
  map_mul' g h := Equiv.ext (move_mul L g h)

theorem faithful [Nonempty T] {L : T → B →+ R}
    (sep : ∀ v w : B, (∀ t, L t v = L t w) → v = w)
    (u : A) (hu : ∀ v : B, D u v = v) :
    Function.Injective (represent D L) := by
  intro g h he
  have ev (t : T) (x : A) : move L g (t, x, 0) = move L h (t, x, 0) :=
    DFunLike.congr_fun he (t, x, 0)
  have last (t : T) (x : A) : L t (g.c + D x g.b) = L t (h.c + D x h.b) := by
    simpa [move] using congrArg (fun p => p.2.2) (ev t x)
  have hc : g.c = h.c := sep _ _ fun t => by simpa using last t 0
  refine Tri.ext ?_ ?_ hc
  · obtain ⟨t⟩ := ‹Nonempty T›
    simpa [move] using congrArg (fun p => p.2.1) (ev t 0)
  · exact sep _ _ fun t => by simpa [hu, hc] using last t u

end Tri
end Bergman
