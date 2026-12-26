import Mathlib.Algebra.Quaternion
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The rational form, splitting matrix and stereographic chart of §3. -/
noncomputable section
namespace Chief741
open Matrix
variable {R S : Type*} [CommRing R] [CommRing S] {p : ℕ}

def disc (p : ℕ) (R : Type*) [CommRing R] : R := (p : R)^3 - 1
abbrev H (p : ℕ) (R : Type*) [CommRing R] := QuaternionAlgebra R (-1) 0 (-(disc p R))

def normForm (q : H p R) := q.re^2 + q.imI^2 + disc p R * (q.imJ^2 + q.imK^2)

def transport (f : R →+* S) (q : H p R) : H p S :=
  ⟨f q.re,f q.imI,f q.imJ,f q.imK⟩

@[simp] theorem map_disc (f : R →+* S) : f (disc p R) = disc p S := by
  simp [disc]

theorem map_norm (f : R →+* S) (q : H p R) :
    normForm (transport f q) = f (normForm q) := by simp [normForm,transport]

theorem transport_mul (f : R →+* S) (a b : H p R) :
    transport f (a*b) = transport f a * transport f b := by
  ext <;> simp [transport]

theorem transport_inj {f : R →+* S} (hf : Function.Injective f) :
    Function.Injective (transport (p := p) f) := by
  intro a b e
  rw [QuaternionAlgebra.ext_iff] at e ⊢
  exact ⟨hf e.1,hf e.2.1,hf e.2.2.1,hf e.2.2.2⟩

def rho (a : R) (q : H p R) : Matrix (Fin 2) (Fin 2) R :=
  !![q.re + a*q.imJ, q.imI - a*q.imK; -q.imI - a*q.imK, q.re - a*q.imJ]

theorem rho_map (f : R →+* S) (a : R) (q : H p R) :
    f.mapMatrix (rho a q) = rho (f a) (transport f q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho,transport]

theorem rho_det {a : R} (ha : a^2 = -disc p R) (q : H p R) :
    (rho a q).det = normForm q := by
  simp [rho,det_fin_two,normForm]
  simp only [show disc p R = -a^2 by rw [ha,neg_neg]]
  ring

theorem rho_mul {a : R} (ha : a^2 = -disc p R) (q r : H p R) :
    rho a (q*r) = rho a q * rho a r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho,mul_apply,Fin.sum_univ_two,show disc p R = -a^2 by rw [ha,neg_neg]] <;> ring

theorem rho_add (a : R) (q r : H p R) : rho a (q+r) = rho a q + rho a r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rho] <;> ring

variable {F : Type*} [Field F]

def decode (p : ℕ) (a : F) (M : Matrix (Fin 2) (Fin 2) F) : H p F :=
  ⟨(M 0 0 + M 1 1)/2, (M 0 1 - M 1 0)/2,
   (M 0 0 - M 1 1)/(2*a), -(M 0 1 + M 1 0)/(2*a)⟩

theorem decode_rho [CharZero F] {a : F} (ha : a ≠ 0) (q : H p F) :
    decode p a (rho a q) = q := by
  ext <;> simp [decode,rho] <;> field_simp <;> ring

theorem rho_decode [CharZero F] {a : F} (ha : a ≠ 0) (M : Matrix (Fin 2) (Fin 2) F) :
    rho a (decode p a M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [decode,rho] <;> field_simp <;> ring

/-- The algebra isomorphism of Lemma 3.1. -/
def splitEquiv [CharZero F] {a : F} (ha : a ≠ 0) (he : a^2 = -disc p F) :
    H p F ≃ₐ[F] Matrix (Fin 2) (Fin 2) F where
  toFun := rho a
  invFun := decode p a
  left_inv := decode_rho ha
  right_inv := rho_decode ha
  map_mul' := rho_mul he
  map_add' := rho_add a
  commutes' r := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rho,Algebra.algebraMap_eq_smul_one,one_apply,
        QuaternionAlgebra.one_re,QuaternionAlgebra.one_imI,QuaternionAlgebra.one_imJ,
        QuaternionAlgebra.one_imK]

def quad (p : ℕ) (v : Fin 3 → R) : R := v 0 ^ 2 + disc p R * (v 1 ^ 2 + v 2 ^ 2)

/-- Formula (3.2) with an explicit inverse for the denominator, also over ℤₚ. -/
def chart (p : ℕ) (v : Fin 3 → R) (b : R) : H p R :=
  ⟨(1-quad p v)*b, 2*v 0*b, 2*v 1*b, 2*v 2*b⟩

def cayley (p : ℕ) (v : Fin 3 → F) : H p F := chart p v (1+quad p v)⁻¹

theorem chart_norm {v : Fin 3 → R} {b : R} (e : (1+quad p v)*b = 1) :
    normForm (chart p v b) = 1 := by
  calc
    _ = ((1+quad p v)*b)^2 := by simp only [chart,normForm,quad]; ring
    _ = _ := by rw [e,one_pow]

@[simp] theorem quad_map (p : ℕ) (f : R →+* S) (v : Fin 3 → R) :
    f (quad p v) = quad p (f ∘ v) := by simp [quad]

theorem chart_map (p : ℕ) (f : R →+* S) (v : Fin 3 → R) (b : R) :
    transport f (chart p v b) = chart p (f ∘ v) (f b) := by
  ext <;> simp [transport,chart,map_ofNat]

theorem chart_map_field (f : R →+* F) {v : Fin 3 → R} {b : R} (e : (1+quad p v)*b = 1) :
    transport f (chart p v b) = cayley p (f ∘ v) := by
  rw [chart_map,cayley]
  have k := congrArg f e
  rw [map_mul,map_add,map_one,quad_map] at k
  rw [inv_eq_of_mul_eq_one_right k]

theorem cayley_map {E : Type*} [Field E] (p : ℕ) (f : F →+* E) (v : Fin 3 → F) :
    transport f (cayley p v) = cayley p (f ∘ v) := by
  rw [cayley,cayley,chart_map,map_inv₀,map_add,map_one,quad_map]

end Chief741
