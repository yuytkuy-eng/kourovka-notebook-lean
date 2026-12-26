import Equalizer.Rank
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Reading labels on cosets

A word acts on left cosets. As it is read from right to left, each positive
generator multiplies a second coordinate by the assigned edge label. The
action of the stabilizer on the base fibre is a character of the subgroup.
No finiteness assumption on the coset space is made.
-/

namespace Equalizer
open FreeGroup (of lift)
open Equiv
noncomputable section

variable (L : Subgroup D)

def origin : D ⧸ L := QuotientGroup.mk (1 : D)

theorem fix_iff (w : D) : w • origin L = origin L ↔ w ∈ L := by
  change (QuotientGroup.mk (s := L) (w * 1) = QuotientGroup.mk (1 : D)) ↔ _
  rw [eq_comm, QuotientGroup.eq]
  simp

variable (f : Fin 3 → (D ⧸ L) → Bit)

def walk : D →* Perm ((D ⧸ L) × Bit) :=
  lift (fun i => edge (MulAction.toPerm (of i : D)) (f i))

theorem walk_of (i : Fin 3) (s : D ⧸ L) (z : Bit) :
    walk L f (of i) (s,z) = ((of i : D) • s, f i s * z) := by
  rw [walk, FreeGroup.lift.of, edge_apply, MulAction.toPerm_apply]

theorem track (w : D) (s : D ⧸ L) :
    ∃ c : Bit, ∀ z : Bit, walk L f w (s,z) = (w • s, c * z) := by
  induction w using FreeGroup.induction_on generalizing s with
  | C1 => exact ⟨1, by simp⟩
  | Cp i => exact ⟨f i s, walk_of L f i s⟩
  | Ci i ih =>
    obtain ⟨c,hc⟩ := ih ((of i : D)⁻¹ • s)
    refine ⟨c⁻¹, ?_⟩
    intro z
    change walk L f (of i)⁻¹ (s,z) = ((of i : D)⁻¹ • s, c⁻¹ * z)
    rw [map_inv]
    apply (walk L f (of i)).injective
    change ∀ z : Bit, walk L f (of i) _ = ((of i : D) • _, c * z) at hc
    rw [Perm.apply_inv_self, hc, smul_inv_smul, mul_inv_cancel_left]
  | Cm v w hv hw =>
    obtain ⟨b,hb⟩ := hw s
    obtain ⟨c,hc⟩ := hv (w • s)
    refine ⟨c * b, fun z => ?_⟩
    rw [map_mul, Perm.mul_apply, hb, hc, mul_smul, mul_assoc]

/-- Character of L read at the coset L. -/
def read : L →* Bit where
  toFun w := (walk L f w.val (origin L,1)).2
  map_one' := by simp
  map_mul' := by
    intro u v
    obtain ⟨b,hb⟩ := track L f v.val (origin L)
    obtain ⟨c,hc⟩ := track L f u.val (origin L)
    rw [(fix_iff L _).mpr v.property] at hb
    simp only [Subgroup.coe_mul, map_mul, Perm.mul_apply, hb, hc, mul_one]

theorem read_gen (i : Fin 3) (hi : (of i : D) ∈ L) :
    read L f ⟨of i,hi⟩ = f i (origin L) := by
  change (walk L f (of i) (origin L,1)).2 = _
  rw [walk_of, mul_one]

/-- Labels on the outward and return paths cancel in the abelian target. -/
theorem read_conj (p : D) (i : Fin 3) (hi : conjWord p (of i) ∈ L) :
    read L f ⟨conjWord p (of i),hi⟩ = f i (p⁻¹ • origin L) := by
  have fixed : (of i : D) • (p⁻¹ • origin L) = p⁻¹ • origin L := by
    apply (MulAction.toPerm p : Perm (D ⧸ L)).injective
    rw [MulAction.toPerm_apply, MulAction.toPerm_apply, smul_inv_smul, ← mul_smul, ← mul_smul]
    exact (fix_iff L _).mpr hi
  obtain ⟨c,hc⟩ := track L f p (p⁻¹ • origin L)
  rw [smul_inv_smul] at hc
  have back : (walk L f p)⁻¹ (origin L,1) = (p⁻¹ • origin L,c⁻¹) := by
    apply (walk L f p).injective
    rw [Perm.apply_inv_self, hc, mul_inv_cancel]
  change (walk L f (p * of i * p⁻¹) (origin L,1)).2 = _
  rw [map_mul, map_mul, map_inv, Perm.mul_apply, back, Perm.mul_apply,
    walk_of, fixed, hc]
  exact (mul_left_comm c _ _).trans (by rw [mul_inv_cancel, mul_one])

theorem read_square (ht : t ^ 2 ∈ L) :
    read L f ⟨t ^ 2,ht⟩ = f 0 (t • origin L) * f 0 (origin L) := by
  change (walk L f (t ^ 2) (origin L,1)).2 = _
  rw [pow_two, map_mul, Perm.mul_apply, t, walk_of, walk_of, mul_one]

end
end Equalizer
