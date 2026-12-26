import Chief741.Pair
import Mathlib.Tactic.NoncommRing

/-! A direct contraction estimate over ℝ in place of the real implicit function theorem. -/
noncomputable section
namespace Chief741
open Filter Subgroup
open scoped Topology Quaternion
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

namespace UnitDist
theorem left (a b c : SU2) : dist (a*b) (a*c) = dist b c := by
  simp only [Subtype.dist_eq,Metric.unitSphere.coe_mul,dist_eq_norm,← mul_sub,norm_mul,
    mem_sphere_zero_iff_norm.mp a.property,one_mul]

theorem right (a b c : SU2) : dist (b*a) (c*a) = dist b c := by
  simp only [Subtype.dist_eq,Metric.unitSphere.coe_mul,dist_eq_norm,← sub_mul,norm_mul,
    mem_sphere_zero_iff_norm.mp a.property,mul_one]

theorem mul (a b c d : SU2) : dist (a*b) (c*d) ≤ dist a c + dist b d := by
  simpa only [left,right] using dist_triangle (a*b) (c*b) (c*d)

theorem inv (a b : SU2) : dist a⁻¹ b⁻¹ = dist a b := by
  rw [← left a,← right b,mul_inv_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one,dist_comm]

/-- Keeping the constant close to 1 makes conjugation insensitive to the conjugator. -/
theorem conj (x y b : SU2) :
    dist (x*b*x⁻¹) (y*b*y⁻¹) ≤ 2 * dist b 1 * dist x y := by
  have h (g : SU2) : g.val * b.val * g.val⁻¹ = 1 + g.val * (b.val-1) * g.val⁻¹ := by
    have ne := ne_zero_of_mem_unit_sphere g
    rw [mul_sub,mul_one,sub_mul,mul_inv_cancel₀ ne]
    abel
  have m (g : SU2) : ‖g.val‖ = 1 := mem_sphere_zero_iff_norm.mp g.2
  have k : ‖x.val⁻¹ - y.val⁻¹‖ = ‖x.val - y.val‖ := by
    simpa only [Subtype.dist_eq,Metric.unitSphere.coe_inv,dist_eq_norm] using inv x y
  simp only [Subtype.dist_eq,Metric.unitSphere.coe_mul,Metric.unitSphere.coe_inv,
    Metric.unitSphere.coe_one,dist_eq_norm]
  rw [h x,h y,add_sub_add_left_eq_sub]
  have e : x.val * (b.val-1) * x.val⁻¹ - y.val * (b.val-1) * y.val⁻¹ =
      (x.val-y.val) * (b.val-1) * x.val⁻¹ + y.val * (b.val-1) * (x.val⁻¹-y.val⁻¹) := by
    noncomm_ring
  rw [e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_inv,m,m,inv_one,k]
  exact le_of_eq (by ring)
end UnitDist

variable {I J : Type*} [Fintype I]

private theorem word_lip (w : Words I J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : J → SU2) (x y : I → SU2),
      dist (ev x a w) (ev y a w) ≤ C * dist x y := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨1,one_pos,by intros; simp [dist_nonneg]⟩
  | Cp z =>
    refine ⟨1,one_pos,?_⟩
    intro a x y
    cases z with
    | inl i => change dist (ev x a (FreeGroup.of (.inl i))) (ev y a (FreeGroup.of (.inl i))) ≤ _
               simpa using dist_le_pi_dist x y i
    | inr j => change dist (ev x a (FreeGroup.of (.inr j))) (ev y a (FreeGroup.of (.inr j))) ≤ _
               simp [dist_nonneg]
  | Ci _ ih =>
    obtain ⟨C,h,k⟩ := ih
    exact ⟨C,h,by intro a x y; rw [map_inv,map_inv,UnitDist.inv]; exact k a x y⟩
  | Cm u v ih ij =>
    obtain ⟨C,h,k⟩ := ih
    obtain ⟨D,g,l⟩ := ij
    refine ⟨C+D,add_pos h g,fun a x y => ?_⟩
    rw [map_mul,map_mul,add_mul]
    exact (UnitDist.mul _ _ _ _).trans (add_le_add (k a x y) (l a x y))

omit [Fintype I] in
private theorem const_limit {b : Words I J} (hb : b ∈ constants I J) :
    ∃ f : (J → SU2) → SU2, Tendsto f (𝓝 1) (𝓝 1) ∧
      ∀ (a : J → SU2) (x : I → SU2), ev x a b = f a := by
  unfold constants at hb
  induction hb using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨j,rfl⟩ := hz
    exact ⟨fun a => a j,(continuous_apply j).tendsto 1,fun a x => ev_const x a j⟩
  | one => exact ⟨fun _ => 1,tendsto_const_nhds,fun _ _ => map_one _⟩
  | inv _ _ ih =>
    obtain ⟨f,h,e⟩ := ih
    exact ⟨fun a => (f a)⁻¹,by simpa using h.inv,by intros; rw [map_inv,e]⟩
  | mul _ _ _ _ ih ij =>
    obtain ⟨f,h,e⟩ := ih
    obtain ⟨g,k,d⟩ := ij
    exact ⟨fun a => f a * g a,by simpa using h.mul k,by intros; rw [map_mul,e,d]⟩

theorem small_law {w : Words I J} (hw : w ∈ laws I J) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a : J → SU2 in 𝓝 1, ∀ x y : I → SU2,
      dist (ev x a w) (ev y a w) ≤ ε * dist x y := by
  unfold laws orbitSub at hw
  induction hw using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨g,_,b,hb,rfl⟩ := hz
    obtain ⟨C,hC,k⟩ := word_lip g
    obtain ⟨f,hf,e⟩ := const_limit hb
    intro ε hε
    have tiny : ∀ᶠ a in 𝓝 (1 : J → SU2), 2 * dist (f a) 1 * C < ε := by
      have lim : Tendsto (fun a => 2 * dist (f a) 1 * C) (𝓝 1) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ)) |>.mul
          (hf.dist (tendsto_const_nhds (x := (1 : SU2))))).mul (tendsto_const_nhds (x := C))
      exact lim.eventually (gt_mem_nhds hε)
    filter_upwards [tiny] with a ha x y
    simp only [map_mul,map_inv,e]
    refine (UnitDist.conj _ _ _).trans ?_
    calc
      _ ≤ 2 * dist (f a) 1 * (C * dist x y) :=
        mul_le_mul_of_nonneg_left (k a x y) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha.le dist_nonneg
  | one =>
    intro ε hε
    exact Eventually.of_forall fun a x y => by simp [mul_nonneg hε.le dist_nonneg]
  | inv _ _ ih =>
    intro ε hε
    filter_upwards [ih ε hε] with a ha x y
    rw [map_inv,map_inv,UnitDist.inv]
    exact ha x y
  | mul _ _ _ _ ih ij =>
    intro ε hε
    filter_upwards [ih _ (half_pos hε),ij _ (half_pos hε)] with a ha hb x y
    rw [map_mul,map_mul]
    apply (UnitDist.mul _ _ _ _).trans
    exact (add_le_add (ha x y) (hb x y)).trans (le_of_eq (by ring))

/-- Uniform uniqueness, even for solutions far from the identity. -/
theorem unique_near (w : I → laws I J) :
    ∀ᶠ a : J → SU2 in 𝓝 1, ∀ x y : I → SU2,
      (∀ i, x i = ev x a (w i)) → (∀ i, y i = ev y a (w i)) → x = y := by
  have h := eventually_all.mpr fun i => small_law (w i).2 (1/2) (by norm_num)
  filter_upwards [h] with a ha x y hx hy
  have k : dist x y ≤ (1/2) * dist x y := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    exact (congrArg₂ dist (hx i) (hy i)).le.trans (ha i x y)
  exact dist_eq_zero.mp (by linarith [dist_nonneg (x := x) (y := y)])

end Chief741
