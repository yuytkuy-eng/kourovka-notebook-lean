import Chief741.Root

noncomputable section
namespace Chief741
open Matrix
variable {p n m k : ℕ} [Fact p.Prime]

theorem sl_ext {x y : SL2 p} (nx : x 0 0 ≠ 0)
    (a : x 0 0 = y 0 0) (b : x 0 1 = y 0 1) (c : x 1 0 = y 1 0) : x = y := by
  have ex := det_eq x
  have ey := det_eq y
  rw [← a,← b,← c] at ey
  have d : x 1 1 = y 1 1 := mul_left_cancel₀ nx (sub_left_inj.mp (ex.trans ey.symm))
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · exact c
  · exact d

/-- Four elementary matrices suffice for the level 2m. -/
theorem gauss {K : Subgroup (SL2 p)} (hm : 1 ≤ m)
    (u : ∀ t : ℤ_[p], (p : ℤ_[p])^m ∣ t → upper t ∈ K)
    (l : ∀ t : ℤ_[p], (p : ℤ_[p])^m ∣ t → lower t ∈ K) :
    P p (m+m) ≤ K := by
  intro x hx
  let q := (p : ℤ_[p])^m
  have h := mem_P.mp hx
  have ha : q*q ∣ x 0 0 - 1 := by simpa [q,pow_add] using h 0 0
  have a : IsUnit (x 0 0) := unit_near
    ((dvd_pow_self _ (by omega : m ≠ 0)).trans ((dvd_mul_right q q).trans ha))
  have h' := mem_P.mp (P_down (Nat.le_add_right m m) hx)
  have hb : q ∣ x 0 1 := by simpa [q,one_apply] using h' 0 1
  have hc : q ∣ x 1 0 := by simpa [q,one_apply] using h' 1 0
  obtain ⟨v,hv⟩ := a.exists_right_inv
  obtain ⟨z,hz⟩ := ha
  let r := q * z
  have hr : q ∣ r := dvd_mul_right _ _
  have ar : 1 + q * r = x 0 0 := by unfold r; linear_combination -hz
  let s := (x 1 0 - r) * v
  let t := (x 0 1 - q) * v
  have hs : q ∣ s := dvd_mul_of_dvd_left (dvd_sub hc hr) v
  have ht : q ∣ t := dvd_mul_of_dvd_left (dvd_sub hb dvd_rfl) v
  have es : s * x 0 0 + r = x 1 0 := by unfold s; linear_combination (x 1 0 - r) * hv
  have et : x 0 0 * t + q = x 0 1 := by unfold t; linear_combination (x 0 1 - q) * hv
  let y := upper q * lower r
  have f : y.val = !![x 0 0,q;r,1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [y,SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two] <;>
      simp [upper,lower,ar]
  have e : x = lower s * y * upper t := by
    apply sl_ext a.ne_zero
    all_goals simp only [SpecialLinearGroup.coe_mul,mul_apply,Fin.sum_univ_two,f]
    all_goals simp [upper,lower,es,et]
  rw [e]
  exact K.mul_mem (K.mul_mem (l s hs) (K.mul_mem (u q dvd_rfl) (l r hr))) (u t ht)

/-- Lemma 6.1 (relative normality inside Pₙ). -/
theorem open_kernel (hn : 1 ≤ n) {K : Subgroup (SL2 p)} (st : Stable n K)
    (h : ∃ x ∈ K, ¬ scalar x) : ∃ k ≥ n, P p k ≤ K := by
  obtain ⟨a,ha⟩ := upper_level hn st h
  obtain ⟨b,hb⟩ := upper_level hn (swap_stable st) (swap_nonscalar h)
  let m := n+a+b
  refine ⟨m+m,by unfold m; omega,gauss (by unfold m; omega) ?_ ?_⟩
  · intro t ht
    exact ha t ((pow_dvd_pow _ (by unfold m; omega : a ≤ m)).trans ht)
  · intro t ht
    have e := hb t ((pow_dvd_pow _ (by unfold m; omega : b ≤ m)).trans ht)
    rwa [Subgroup.mem_comap,swap_upper] at e

theorem scalar_deep {x : SL2 p} (s : scalar x) (h : x ∈ P p 2) : x = 1 := by
  have d := det_eq x
  rw [s.1,mul_zero,sub_zero,← s.2.2,← sq] at d
  rcases sq_eq_one_iff.mp d with e|e
  · apply SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [s.1,s.2.1,← s.2.2,e,one_apply]
  · have a : (p : ℤ_[p])^2 ∣ -1 - 1 := by simpa [e] using mem_P.mp h 0 0
    rw [show (-1 : ℤ_[p])-1 = -2 by ring,dvd_neg] at a
    exact (two_not_deep p a).elim

end Chief741
