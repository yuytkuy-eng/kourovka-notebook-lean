import Chief741.Branch
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
namespace Chief741
open Filter
open scoped Topology NNReal
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
variable {p r : ℕ} [Fact p.Prime] {I J : Type*}

theorem int_generic {F : Type*} [Field F] [CharZero F] {x : J → F}
    (h : AlgebraicIndependent ℚ x) : AlgebraicIndependent ℤ x :=
  AlgebraicIndependent.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ) h

theorem real_fixed [Fintype I] (w : I → laws I J) :
    ∀ᶠ a : J → SU2 in 𝓝 1, ∃ x : I → SU2, ∀ i, x i = ev x a (w i) := by
  have h := eventually_all.mpr fun i => small_law (w i).2 (1/2) (by norm_num)
  filter_upwards [h] with a ha
  let f : (I → SU2) → I → SU2 := fun x i => ev x a (w i)
  have c : ContractingWith (1/2 : ℝ≥0) f := by
    refine ⟨(div_lt_iff₀ (by norm_num : (0 : ℝ≥0) < 2)).mpr (by norm_num),LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using ha i x y
  exact ⟨c.fixedPoint f,fun i => congrFun c.fixedPoint_isFixedPt.symm i⟩

/-- A converging sequence of solutions on a generic real ray.
Independence holds for the limiting direction and for each parameter tuple. -/
structure RealPath (p : ℕ) [Fact p.Prime] {I : Type*} {r : ℕ} (w : I → laws I (Fin r)) where
  h : ℕ → ℝ
  v : ℕ → Fin r × Fin 3 → ℝ
  u : Fin r × Fin 3 → ℝ
  y : ℕ → I → SU2
  y₀ : I → SU2
  pos : ∀ i, h i ≠ 0
  hz : Tendsto h atTop (𝓝 0)
  vu : Tendsto v atTop (𝓝 u)
  gen : AlgebraicIndependent ℤ u
  generic : ∀ i, AlgebraicIndependent ℤ (h i • v i)
  sol : ∀ k i, y k i = ev (y k) (realTuple p (h k • v k)) (w i)
  conv : Tendsto y atTop (𝓝 y₀)

namespace RealPath
variable {w : I → laws I (Fin r)}

theorem exists_path [Fintype I] (p : ℕ) [Fact p.Prime] (w : I → laws I (Fin r)) :
    Nonempty (RealPath p w) := by
  let V := Fin r × Fin 3 → ℝ
  have dense := generic_dense ℝ (Fin r × Fin 3)
  obtain ⟨u,gu⟩ := dense.nonempty
  let h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have pos (k) : 0 < h k := by unfold h; positivity
  have hz : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ex (k : ℕ) : ∃ v : V, dist v u < h k ∧ AlgebraicIndependent ℚ (h k • v) := by
    let e : V ≃ₜ V := Homeomorph.smulOfNeZero (h k) (pos k).ne'
    obtain ⟨v,hv,hg⟩ := Metric.dense_iff.mp (dense.preimage e.isOpenMap) u (h k) (pos k)
    exact ⟨v,hv,hg⟩
  choose v near ind using ex
  have vu : Tendsto v atTop (𝓝 u) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
        (fun _ => dist_nonneg) (fun k => (near k).le))
  have lim : Tendsto (fun k => h k • v k) atTop (𝓝 0) := by simpa using hz.smul vu
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((realTuple_limit p r).comp lim).eventually (real_fixed w))
  choose y hy using fun k => hN (N+k) (Nat.le_add_right _ _)
  obtain ⟨y₀,s,hs,conv⟩ := CompactSpace.tendsto_subseq y
  let a := fun k => N + s k
  have ha : Tendsto a atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left (s k) N) hs.tendsto_atTop
  exact ⟨⟨h ∘ a,v ∘ a,u,y ∘ s,y₀,fun k => (pos _).ne',hz.comp ha,vu.comp ha,
    int_generic gu,fun k => int_generic (ind _),fun k => hy (s k),conv⟩⟩

variable (d : RealPath p w)
def t (k : ℕ) := d.h k • d.v k
def b (j : Fin r) (k : ℕ) := (1+quad p (fun a => d.t k (j,a)))⁻¹
def word (z : Words I (Fin r)) (k : ℕ) := ev (d.y k) (realTuple p (d.t k)) z

theorem t_limit : Tendsto d.t atTop (𝓝 0) := by
  simpa only [t,zero_smul] using d.hz.smul d.vu

theorem b_limit (j : Fin r) : Tendsto (d.b j) atTop (𝓝 1) := by
  have c : Continuous (fun x : Fin r × Fin 3 → ℝ => (1+quad p (fun a => x (j,a)))⁻¹) := by
    apply Continuous.inv₀
    · unfold quad; fun_prop
    · exact fun _ => (quad_pos p _).ne'
  simpa [b,quad,Function.comp_def] using (c.tendsto 0).comp d.t_limit

theorem word_limit (z : Words I (Fin r)) :
    Tendsto (d.word z) atTop (𝓝 (ev d.y₀ 1 z)) := by
  unfold word
  induction z using FreeGroup.induction_on with
  | C1 => simp only [map_one]; exact tendsto_const_nhds
  | Cp x =>
    cases x with
    | inl i =>
      change Tendsto (fun k => ev _ _ (FreeGroup.of (.inl i))) _ (𝓝 (ev _ _ (FreeGroup.of (.inl i))))
      simp only [ev_var]
      exact tendsto_pi_nhds.mp d.conv i
    | inr j =>
      change Tendsto (fun k => ev _ _ (FreeGroup.of (.inr j))) _ (𝓝 (ev _ _ (FreeGroup.of (.inr j))))
      simp only [ev_const]
      exact tendsto_pi_nhds.mp ((realTuple_limit p r).comp d.t_limit) j
  | Ci _ h => simp only [map_inv]; exact h.inv
  | Cm _ _ a c => simp only [map_mul]; exact a.mul c

end RealPath
end Chief741
