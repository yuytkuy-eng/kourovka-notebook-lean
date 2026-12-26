import Equalizer.Base

/-!
# A six-state action certifying both embeddings

Reading g(w) at state zero sends (0,z) to (0,w*z). This simultaneously
proves injectivity and excludes b from the image, since b changes state.
-/

namespace Equalizer

open Equiv
open FreeGroup (of lift)

private def pa : Perm (Fin 6) where
  toFun := ![0, 4, 3, 5, 1, 2]
  invFun := ![0, 4, 5, 2, 1, 3]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def pb : Perm (Fin 6) where
  toFun := ![1, 2, 3, 4, 0, 5]
  invFun := ![4, 0, 1, 2, 3, 5]
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def lab : Fin 6 → D :=
  ![t, 1, 1, 1, (t * x)⁻¹, (t ^ 2 * y)⁻¹]

private def decoder : F →* Perm (Fin 6 × D) :=
  lift ![edge pa lab, edge pb (fun _ => (1 : D))]

private theorem decode_a : decoder a = edge pa lab := by simp [decoder, a]
private theorem decode_b : decoder b = edge pb (fun _ => (1 : D)) := by simp [decoder, b]

private theorem decode_u (z : D) : decoder u (0,z) = (0, x * z) := by
  simp only [u, pow_two, map_mul, map_inv, decode_a, decode_b, Perm.mul_apply,
    edge_apply, edge_inv, one_mul]
  change ((0 : Fin 6), t⁻¹ * (((t * x)⁻¹)⁻¹ * z)) = _
  rw [inv_inv, mul_assoc, inv_mul_cancel_left]

private theorem decode_v (z : D) : decoder v (0,z) = (0, y * z) := by
  simp only [v, pow_two, map_mul, map_inv, decode_a, decode_b, mul_inv_rev, Perm.mul_apply,
    edge_apply, edge_inv, one_mul]
  change ((0 : Fin 6), t⁻¹ * (t⁻¹ * ((1 : D)⁻¹ * (((t ^ 2 * y)⁻¹)⁻¹ * z)))) = _
  congr 1
  simp only [pow_two, inv_inv, inv_one, one_mul]
  group

private theorem decode (w : D) (z : D) : decoder (g w) (0,z) = (0, w * z) := by
  induction w using FreeGroup.induction_on generalizing z with
  | C1 => simp
  | Cp i =>
    change decoder (g (of i)) (0,z) = (0, of i * z)
    fin_cases i
    · change decoder (g t) (0,z) = (0,t*z)
      rw [g_t, decode_a]
      rfl
    · change decoder (g x) (0,z) = (0,x*z)
      rw [g_x, decode_u]
    · change decoder (g y) (0,z) = (0,y*z)
      rw [g_y, decode_v]
  | Ci i ih =>
    rw [map_inv, map_inv]
    apply (decoder (g (pure i))).injective
    rw [Perm.apply_inv_self, ih, mul_inv_cancel_left]
  | Cm p q hp hq =>
    rw [map_mul, map_mul, Perm.mul_apply, hq, hp, mul_assoc]

theorem g_injective : Function.Injective g := by
  intro p q eq
  have same := decode p 1
  rw [eq, decode, mul_one, mul_one] at same
  exact (Prod.mk.inj same).2.symm

theorem b_not_mem : b ∉ g.range := by
  rintro ⟨w, hw⟩
  have same := decode w 1
  rw [hw, decode_b] at same
  exact (by decide : (1 : Fin 6) ≠ 0) (congrArg Prod.fst same)

private def swapAB : F →* F := lift ![b,a]
private def flipXY : D →* D := lift ![t,x⁻¹,y⁻¹]

private theorem flip_flip (w : D) : flipXY (flipXY w) = w := by
  have e : flipXY.comp flipXY = MonoidHom.id D := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;> simp [flipXY, t, x, y]
  exact DFunLike.congr_fun e w

private theorem symmetry (w : D) : g (flipXY w) = swapAB (h w) := by
  have e : g.comp flipXY = swapAB.comp h := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · simp [flipXY, h, swapAB, b]
    · simp [flipXY, h, swapAB, u, a, b, pow_two, mul_inv_rev]
    · simp [flipXY, h, swapAB, v, a, b, pow_two, mul_inv_rev]
  exact DFunLike.congr_fun e w

theorem h_injective : Function.Injective h := by
  intro p q he
  have hf : flipXY p = flipXY q := g_injective (by rw [symmetry, symmetry, he])
  simpa only [flip_flip] using congrArg flipXY hf

end Equalizer
