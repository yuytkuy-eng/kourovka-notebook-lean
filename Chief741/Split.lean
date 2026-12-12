import Chief741.Model
import Chief741.Root
import Mathlib.NumberTheory.Padics.Hensel

noncomputable section
namespace Chief741
open Matrix Polynomial
variable {p n s : ℕ} [hp : Fact p.Prime]

/-- The splitting unit exists also over the dyadic integers. -/
theorem splitting_unit (p : ℕ) [hp : Fact p.Prime] :
    ∃ a : ℤ_[p], IsUnit a ∧ a^2 = -disc p ℤ_[p] := by
  have pp : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have b : ‖(p : ℤ_[p])‖ ≤ ‖(2 : ℤ_[p])‖ := by
    by_contra! bad
    apply two_not_deep p
    rw [← Ideal.mem_span_singleton,← PadicInt.norm_le_pow_iff_mem_span_pow,
      PadicInt.norm_le_pow_iff_norm_lt_pow_add_one]
    rw [PadicInt.norm_p] at bad
    norm_num
    simpa using bad
  have sm : ‖(p : ℤ_[p])^3‖ < ‖(2 : ℤ_[p])‖^2 := by
    rw [norm_pow]
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (norm_nonneg _) b 2)
    have lt : ‖(p : ℤ_[p])‖ < 1 := by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ pp
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr (p_ne_zero _)) _) lt
  let F : Polynomial ℤ_[p] := X^2 + C (disc p ℤ_[p])
  have de : F.derivative.eval 1 = 2 := by norm_num [F,derivative_X_pow,-map_disc]
  have fe : F.eval 1 = (p : ℤ_[p])^3 := by simp [F,disc]
  obtain ⟨a,ha,near,_,_⟩ := hensels_lemma (F := F) (a := 1) (by rw [fe,de]; exact sm)
  rw [de] at near
  have dv := (PadicInt.norm_lt_one_iff_dvd (a-1)).mp
    (near.trans_le (PadicInt.norm_le_one _))
  exact ⟨a,unit_near dv,eq_neg_of_add_eq_zero_left (by simpa [F,-map_disc] using ha)⟩

def liftMat (x : SL2 p) : Matrix (Fin 2) (Fin 2) ℚ_[p] :=
  PadicInt.Coe.ringHom.mapMatrix x.val

theorem liftMat_mul (x y : SL2 p) : liftMat (x*y) = liftMat x * liftMat y := by
  simp [liftMat,SpecialLinearGroup.coe_mul]

theorem liftMat_inj (p : ℕ) [Fact p.Prime] : Function.Injective (liftMat (p := p)) := by
  intro x y h
  apply SpecialLinearGroup.ext
  intro i j
  exact Subtype.ext (congrArg (fun M => M i j) h)

theorem liftMat_det (x : SL2 p) : (liftMat x).det = 1 := by
  rw [liftMat,← RingHom.map_det,x.property,map_one]

theorem split_coeff {a : ℤ_[p]} (he : a^2 = -disc p ℤ_[p]) :
    (a : ℚ_[p])^2 = -disc p ℚ_[p] := by
  have h := congrArg (PadicInt.Coe.ringHom (p := p)) he
  rw [map_pow,map_neg,map_disc] at h
  exact h

theorem quad_zero {v : Fin 3 → ℤ_[p]} (h : ∀ i, (p : ℤ_[p])^s ∣ v i) :
    res p s (quad p v) = 0 := by
  have a (i) : res p s (v i) = 0 := by
    rw [← RingHom.mem_ker,res,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact h i
  simp [quad_map,quad,a]

/-- Formula (3.3), one generator at a time. -/
theorem make_mark {a : ℤ_[p]} (he : a^2 = -disc p ℤ_[p]) (hn : 1 ≤ n) (ns : n ≤ s)
    {v : Fin 3 → ℤ_[p]} (h : ∀ i, (p : ℤ_[p])^s ∣ v i) :
    ∃ g : P p n, g.val ∈ P p s ∧ liftMat g =
      rho (a : ℚ_[p]) (cayley p (fun i => (v i : ℚ_[p]))) := by
  have q := quad_zero h
  have dv : (p : ℤ_[p])^s ∣ quad p v := by
    rwa [← RingHom.mem_ker,res,PadicInt.ker_toZModPow,Ideal.mem_span_singleton] at q
  obtain ⟨b,hb⟩ := (unit_near (x := 1+quad p v) (by
    rw [add_sub_cancel_left]
    exact (dvd_pow_self _ (by omega : s ≠ 0)).trans dv)).exists_right_inv
  let x : SL2 p := ⟨rho a (chart p v b),(rho_det he _).trans (chart_norm hb)⟩
  have xs : x ∈ P p s := by
    have e := congrArg (res p s) hb
    rw [map_mul,map_add,map_one,q,add_zero,one_mul] at e
    have z : (res p s) ∘ v = 0 := by
      funext i
      change res p s (v i) = 0
      rw [← RingHom.mem_ker,res,PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
      exact h i
    rw [P,MonoidHom.mem_ker]
    apply Subtype.ext
    change (res p s).mapMatrix (rho a (chart p v b)) = 1
    rw [rho_map,chart_map,z,e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rho,chart,quad,one_apply]
  refine ⟨⟨x,P_down ns xs⟩,xs,?_⟩
  change PadicInt.Coe.ringHom.mapMatrix (rho a (chart p v b)) = _
  rw [rho_map,chart_map_field _ hb]
  rfl

end Chief741
