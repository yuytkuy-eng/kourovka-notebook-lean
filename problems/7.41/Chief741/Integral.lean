import Chief741.Branch
import Chief741.WordRing

noncomputable section
namespace Chief741.Data
open Matrix
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000

variable {p n r : ℕ} [Fact p.Prime] (D : Data p n r)

private theorem two_divides_square (p : ℕ) [Fact p.Prime] : (2 : ℤ_[p]) ∣ (p : ℤ_[p])^2 := by
  obtain ⟨a,h|h⟩ := ValuationRing.cond (2 : ℤ_[p]) ((p : ℤ_[p])^2)
  · exact ⟨a,h.symm⟩
  · exact (two_not_deep p ⟨a,h.symm⟩).elim

/-- Integrality of all four inverse coordinates, including when p = 2. -/
theorem integral_exists (x : D.group) :
    ∃ q : H p ℤ_[p], transport PadicInt.Coe.ringHom q = D.coord x := by
  let m : Mat p := x.val.val.val
  have deep : x.val.val ∈ P p 2 := P_down (le_max_left _ _) (D.group_deep x)
  have h (i j : Fin 2) : (2 : ℤ_[p]) ∣ m i j - (1 : Mat p) i j :=
    (two_divides_square _).trans (mem_P.mp deep i j)
  have a : (2 : ℤ_[p]) ∣ m 0 0 - 1 := by simpa using h 0 0
  have b : (2 : ℤ_[p]) ∣ m 0 1 := by simpa using h 0 1
  have c : (2 : ℤ_[p]) ∣ m 1 0 := by simpa using h 1 0
  have d : (2 : ℤ_[p]) ∣ m 1 1 - 1 := by simpa using h 1 1
  have sa : (2 : ℤ_[p]) ∣ m 0 0 + m 1 1 := by
    convert dvd_add (dvd_add a d) (dvd_refl (2 : ℤ_[p])) using 1; ring
  have da : (2 : ℤ_[p]) ∣ m 0 0 - m 1 1 := by
    convert dvd_sub a d using 1; ring
  have ua {z : ℤ_[p]} (hz : 2 ∣ z) : 2 * D.alpha ∣ z := by
    obtain ⟨v,hv⟩ := D.unit.exists_right_inv
    obtain ⟨k,rfl⟩ := hz
    exact ⟨v*k,by rw [mul_assoc,← mul_assoc D.alpha,hv,one_mul]⟩
  obtain ⟨w,ew⟩ := sa
  obtain ⟨i,ei⟩ := dvd_sub b c
  obtain ⟨j,ej⟩ := ua da
  obtain ⟨k,ek⟩ := ua (dvd_neg.mpr (dvd_add b c))
  let f := PadicInt.Coe.ringHom (p := p)
  refine ⟨⟨w,i,j,k⟩,?_⟩
  change transport f _ = decode p (f D.alpha) (f.mapMatrix m)
  have divide {a b c : ℤ_[p]} (eq : a = b*c) (hn : f b ≠ 0) : f c = f a / f b := by
    apply (eq_div_iff hn).mpr
    rw [eq,map_mul,mul_comm]
  have h₂ : f 2 ≠ 0 := by rw [map_ofNat]; exact two_ne_zero
  have hα : f (2*D.alpha) ≠ 0 := by rw [map_mul]; exact mul_ne_zero h₂ D.alpha_ne
  apply QuaternionAlgebra.ext
  · change f w = (f (m 0 0) + f (m 1 1))/2
    simpa only [map_add,map_ofNat] using divide ew h₂
  · change f i = (f (m 0 1) - f (m 1 0))/2
    simpa only [map_sub,map_ofNat] using divide ei h₂
  · change f j = (f (m 0 0) - f (m 1 1))/(2*f D.alpha)
    simpa only [map_sub,map_mul,map_ofNat] using divide ej hα
  · change f k = -(f (m 0 1) + f (m 1 0))/(2*f D.alpha)
    simpa only [map_add,map_neg,map_mul,map_ofNat] using divide ek hα

def integral (x : D.group) := (D.integral_exists x).choose
theorem integral_spec (x : D.group) :
    transport PadicInt.Coe.ringHom (D.integral x) = D.coord x := (D.integral_exists x).choose_spec

theorem integral_mul (x y : D.group) :
    D.integral (x*y) = D.integral x * D.integral y := by
  apply transport_inj (f := PadicInt.Coe.ringHom) Subtype.val_injective
  rw [transport_mul,integral_spec,integral_spec,integral_spec,coord_mul]

theorem integral_one : D.integral 1 = 1 := by
  apply transport_inj (f := PadicInt.Coe.ringHom) Subtype.val_injective
  rw [integral_spec,transport_one]
  apply (splitEquiv D.alpha_ne (split_coeff D.split)).injective
  rw [map_one]
  change rho _ (decode p _ (liftMat (1 : SL2 p))) = 1
  rw [rho_decode D.alpha_ne]
  simp [liftMat]

theorem inverse_exists (i : Fin r) :
    ∃ b : ℤ_[p], (1+quad p (fun k => D.z (i,k))) * b = 1 := by
  have dv : (p : ℤ_[p])^(max 2 n) ∣ quad p (fun k => D.z (i,k)) := by
    rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow, RingHom.mem_ker]
    exact quad_zero fun k => D.small (i,k)
  apply IsUnit.exists_right_inv
  apply unit_near
  rw [add_sub_cancel_left]
  exact (dvd_pow_self _ (by omega : max 2 n ≠ 0)).trans dv

def inverse (i : Fin r) := (D.inverse_exists i).choose

theorem inverse_eq (i) : (1+quad p (fun k => D.z (i,k))) * D.inverse i = 1 :=
  (D.inverse_exists i).choose_spec

theorem integral_mark (i : Fin r) :
    D.integral (Chief741.marks D.marks i) = chart p (fun k => D.z (i,k)) (D.inverse i) := by
  apply transport_inj (f := PadicInt.Coe.ringHom) Subtype.val_injective
  rw [integral_spec,coord_mark,chart_map_field _ (D.inverse_eq i)]
  rfl

end Chief741.Data
