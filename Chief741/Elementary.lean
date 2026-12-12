import Chief741.Padic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! An elementary proof of the openness assertion in Lemma 6.1.
We work inside SL₂, so that the level of the conjugators is always explicit. -/
noncomputable section
namespace Chief741
open Matrix
variable {p n m : ℕ} [Fact p.Prime]

def upper (t : ℤ_[p]) : SL2 p := ⟨!![1,t;0,1], by simp [det_fin_two]⟩
def lower (t : ℤ_[p]) : SL2 p := ⟨!![1,0;t,1], by simp [det_fin_two]⟩

def scalar (x : SL2 p) : Prop := x 1 0 = 0 ∧ x 0 1 = 0 ∧ x 0 0 = x 1 1

def Stable (n : ℕ) (K : Subgroup (SL2 p)) :=
  ∀ x ∈ K, ∀ g ∈ P p n, g * x * g⁻¹ ∈ K

theorem p_ne_zero (p : ℕ) [hp : Fact p.Prime] : (p : ℤ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr hp.out.ne_zero

theorem unit_near {x : ℤ_[p]} (h : (p : ℤ_[p]) ∣ x - 1) : IsUnit x := by
  by_contra ne
  have k := (PadicInt.norm_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp ne)
  have u : (p : ℤ_[p]) ∣ 1 := by simpa using dvd_sub k h
  have z : (p : ℤ_[p]) ^ 1 ∣ (↑(1 : ℤ) : ℤ_[p]) := by simpa using u
  have hh := (PadicInt.pow_p_dvd_int_iff 1 1).mp z
  have hp : p.Prime := Fact.out
  simp only [pow_one,Int.natCast_dvd_natCast] at hh
  exact hp.not_dvd_one (by exact_mod_cast hh)

theorem det_eq (x : SL2 p) : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 1 := by
  simpa only [det_fin_two] using x.property

theorem upper_mem {t : ℤ_[p]} (h : (p : ℤ_[p])^n ∣ t) : upper t ∈ P p n := by
  apply mem_P.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper,one_apply,h]

theorem lower_mem {t : ℤ_[p]} (h : (p : ℤ_[p])^n ∣ t) : lower t ∈ P p n := by
  apply mem_P.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lower,one_apply,h]

theorem upper_mul (s t : ℤ_[p]) : upper s * upper t = upper (s+t) := by
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [upper,SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two,add_comm]

theorem upper_inv (s : ℤ_[p]) : (upper s)⁻¹ = upper (-s) := by
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper,SpecialLinearGroup.coe_inv,adjugate_fin_two]

theorem lower_inv (s : ℤ_[p]) : (lower s)⁻¹ = lower (-s) := by
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lower,SpecialLinearGroup.coe_inv,adjugate_fin_two]

variable {K : Subgroup (SL2 p)}

theorem exists_lower_left (st : Stable n K) (h : ∃ x ∈ K, ¬ scalar x) :
    ∃ x ∈ K, x 1 0 ≠ 0 := by
  obtain ⟨x,hx,ns⟩ := h
  by_contra! e
  let q := (p : ℤ_[p]) ^ n
  have nq : q ≠ 0 := pow_ne_zero _ (p_ne_zero p)
  have c (t : ℤ_[p]) (ht : q ∣ t) : t * (x 0 0 - x 1 1 - t * x 0 1) = 0 := by
    have k := e _ (st x hx _ (lower_mem ht))
    rw [lower_inv] at k
    simp only [SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two,e x hx] at k
    simp [lower] at k
    linear_combination k
  have a := (mul_eq_zero.mp (c q dvd_rfl)).resolve_left nq
  have b := (mul_eq_zero.mp (c (-q) (dvd_neg.mpr dvd_rfl))).resolve_left (neg_ne_zero.mpr nq)
  have eq : x 0 0 = x 1 1 := by
    have u : (2 : ℤ_[p]) * (x 0 0 - x 1 1) = 0 := by linear_combination a + b
    exact sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_left (by norm_num))
  have z : x 0 1 = 0 := by
    apply (mul_eq_zero.mp (show q * x 0 1 = 0 by rw [eq] at a; simpa using a)).resolve_left nq
  exact ns ⟨e x hx,z,eq⟩

/-- Swapping both coordinates permits reusing the upper root argument. -/
def swapHom (p : ℕ) [Fact p.Prime] : SL2 p →* SL2 p where
  toFun x := ⟨!![x 1 1,x 1 0;x 0 1,x 0 0], by
    simp [det_fin_two,mul_comm]; simpa [mul_comm] using det_eq x⟩
  map_one' := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [one_apply]
  map_mul' x y := by
    apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two,add_comm]

theorem swap_swap (x : SL2 p) : swapHom p (swapHom p x) = x := by
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

theorem swap_P {x : SL2 p} (hx : x ∈ P p n) : swapHom p x ∈ P p n := by
  apply mem_P.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact mem_P.mp hx 1 1
  · exact mem_P.mp hx 1 0
  · exact mem_P.mp hx 0 1
  · exact mem_P.mp hx 0 0

theorem swap_stable (st : Stable n K) : Stable n (K.comap (swapHom p)) := by
  intro x hx g hg
  rw [Subgroup.mem_comap,map_mul,map_mul,map_inv]
  exact st _ hx _ (swap_P hg)

theorem swap_nonscalar (h : ∃ x ∈ K, ¬ scalar x) :
    ∃ x ∈ K.comap (swapHom p), ¬ scalar x := by
  obtain ⟨x,hx,k⟩ := h
  exact ⟨swapHom p x,by rwa [Subgroup.mem_comap,swap_swap],fun a =>
    k ⟨a.2.1,a.1,a.2.2.symm⟩⟩

theorem swap_upper (t : ℤ_[p]) : swapHom p (upper t) = lower t := by
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

end Chief741
