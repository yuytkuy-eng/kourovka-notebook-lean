import Chief741.Elementary
import Mathlib.Tactic.Linarith

noncomputable section
namespace Chief741
open Matrix
variable {p n : ℕ} [Fact p.Prime] {K : Subgroup (SL2 p)}

/-- Conjugated upper transvection. -/
def twist (x : SL2 p) (t : ℤ_[p]) := x * upper t * x⁻¹

private theorem twist_eq (x : SL2 p) (t : ℤ_[p]) :
    (twist x t).val = !![1 - x 0 0 * x 1 0 * t, (x 0 0)^2 * t;
      -(x 1 0)^2 * t, 1 + x 0 0 * x 1 0 * t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [twist,SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two] <;>
    simp [upper,SpecialLinearGroup.coe_inv,adjugate_fin_two]
  · linear_combination det_eq x
  · ring
  · ring
  · linear_combination det_eq x

private theorem twist_rel (st : Stable n K) {x : SL2 p} (hx : x ∈ K)
    {t : ℤ_[p]} (ht : (p : ℤ_[p])^n ∣ t) : twist x t * (upper t)⁻¹ ∈ K := by
  have a := K.mul_mem hx (st _ (K.inv_mem hx) _ (upper_mem ht))
  simpa only [twist,mul_assoc] using a

private theorem correct_word {G : Type*} [Group G] (a b u v : G) :
    a * u * b * (u * u * v)⁻¹ =
      a * u⁻¹ * (u * u * (b * v⁻¹) * (u * u)⁻¹) := by group

/-- The right correction makes the word trivial modulo K. -/
theorem triangular_mem (st : Stable n K) {x : SL2 p} (hx : x ∈ K)
    {q r : ℤ_[p]} (hq : (p : ℤ_[p])^n ∣ q) (hr : (p : ℤ_[p])^n ∣ r) :
    twist x q * upper q * twist x r * upper (-(q+q+r)) ∈ K := by
  have h := K.mul_mem (twist_rel st hx hq)
    (st _ (twist_rel st hx hr) _ (upper_mem (dvd_add hq hq)))
  rw [← upper_inv,← upper_mul,← upper_mul]
  rw [← upper_mul] at h
  rw [correct_word]
  exact h

private theorem triangular_entries (x : SL2 p) (q r : ℤ_[p])
    (h : q + (1 - (x 1 0)^2 * q^2) * r = 0) :
    let g := twist x q * upper q * twist x r * upper (-(q+q+r))
    g 1 0 = 0 ∧ g 1 1 = 1 - (x 1 0)^2 * q^2 := by
  have a : (twist x q * upper q * twist x r) 1 0 = 0 := by
    simp only [SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two,twist_eq]
    simp [upper]
    linear_combination -(x 1 0)^2 * h
  have b : (twist x q * upper q * twist x r) 1 1 = 1 - (x 1 0)^2 * q^2 := by
    simp only [SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two,twist_eq]
    simp [upper]
    linear_combination x 0 0 * x 1 0 * h
  dsimp only
  generalize twist x q * upper q * twist x r = y at a b ⊢
  simp [SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two,upper,a,b]

theorem scale_upper {g : SL2 p} (h : g 1 0 = 0) (z : ℤ_[p]) :
    g * upper ((g 1 1)^2 * z) = upper z * g := by
  have e := det_eq g
  rw [h,mul_zero,sub_zero] at e
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two] <;>
    simp [upper,h]
  linear_combination g 1 1 * z * e

theorem root_from_triangular (st : Stable n K) {g : SL2 p} (hg : g ∈ K)
    (hc : g 1 0 = 0) (z : ℤ_[p]) (hz : (p : ℤ_[p])^n ∣ z) :
    upper ((1 - (g 1 1)^2) * z) ∈ K := by
  have h := twist_rel st hg (dvd_mul_of_dvd_right hz ((g 1 1)^2))
  rw [twist,scale_upper hc,mul_inv_cancel_right,upper_inv,upper_mul] at h
  convert h using 2
  ring

theorem two_not_deep (p : ℕ) [hp : Fact p.Prime] : ¬ (p : ℤ_[p])^2 ∣ 2 := by
  intro h
  have k : (p : ℤ_[p])^2 ∣ (↑(2 : ℤ) : ℤ_[p]) := by simpa using h
  have l : p^2 ∣ 2 := by exact_mod_cast (PadicInt.pow_p_dvd_int_iff 2 2).mp k
  have m := Nat.le_of_dvd (by decide : 0 < 2) l
  have hp' := hp.out.two_le
  nlinarith

theorem upper_level (hn : 1 ≤ n) (st : Stable n K) (h : ∃ x ∈ K, ¬ scalar x) :
    ∃ m : ℕ, ∀ t : ℤ_[p], (p : ℤ_[p])^m ∣ t → upper t ∈ K := by
  obtain ⟨x,hx,c⟩ := exists_lower_left st h
  let q := (p : ℤ_[p])^n
  have q0 : q ≠ 0 := pow_ne_zero n (p_ne_zero _)
  have pq : (p : ℤ_[p]) ∣ q := dvd_pow_self _ (by omega : n ≠ 0)
  let d := 1 - (x 1 0)^2 * q^2
  have pd : (p : ℤ_[p]) ∣ d - 1 := by
    unfold d
    rw [sub_right_comm,sub_self,zero_sub,dvd_neg,sq q]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pq _) _
  obtain ⟨u,hu⟩ := (unit_near pd).exists_right_inv
  let r := -(q*u)
  have er : q + d * r = 0 := by
    unfold r
    linear_combination -q * hu
  have hr : q ∣ r := dvd_neg.mpr (dvd_mul_right _ _)
  let g := twist x q * upper q * twist x r * upper (-(q+q+r))
  have mg : g ∈ K := triangular_mem st hx dvd_rfl hr
  obtain ⟨gc,gd⟩ := triangular_entries x q r er
  have sqne : (g 1 1)^2 ≠ 1 := by
    rw [gd,sq_ne_one_iff]
    constructor
    · have H := mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 2 q0)
      intro bad
      exact H (by linear_combination -bad)
    · intro bad
      have ee : (x 1 0)^2 * q^2 = 2 := by linear_combination -bad
      exact two_not_deep p (ee ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd pq 2) ((x 1 0)^2))
  let a := (1 - (g 1 1)^2) * q
  have na : a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm sqne)) q0
  have dv : a ∣ (p : ℤ_[p])^a.valuation := by
    refine ⟨↑(PadicInt.unitCoeff na)⁻¹,?_⟩
    conv => rhs; lhs; rw [PadicInt.unitCoeff_spec na]
    rw [mul_right_comm,Units.mul_inv,one_mul]
  refine ⟨a.valuation,fun t ht => ?_⟩
  obtain ⟨b,rfl⟩ := dv.trans ht
  simpa only [a,mul_assoc] using root_from_triangular st mg gc (q*b) (dvd_mul_right _ _)

end Chief741
