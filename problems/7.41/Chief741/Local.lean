import Chief741.Joint
import Chief741.Generate

noncomputable section
namespace Chief741.Data.Realization
open Filter
open scoped Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
variable {p n r : ℕ} [Fact p.Prime] {I : Type*} {D : Data p n r} {F : Subgroup D.group}

def proj (p : ℕ) [Fact p.Prime] : Both p ℕ →+* ℚ_[p] :=
  PadicInt.Coe.ringHom.comp (pad p ℕ)

variable (a : Realization D F I)

theorem proj_t (j) : proj p (a.model.t j) = D.partMap F (D.tau F j) := rfl

theorem proj_b (j) : proj p (a.model.b j) ∈ (D.partMap F).range := by
  have h := congrArg PadicInt.Coe.ringHom (D.inverse_eq j)
  rw [map_mul,map_add,map_one,quad_map] at h
  refine ⟨(1+quad p (fun k => D.tau F (j,k)))⁻¹,?_⟩
  rw [map_inv₀,map_add,map_one,quad_map]
  exact inv_eq_of_mul_eq_one_right h

theorem proj_q (w) :
    transport (proj p) (a.model.q w) = transport (D.partMap F) (D.partCoord F (a.word w)) :=
  D.integral_spec (a.word w).val

theorem in_range (x : a.model.ringB) : proj p x.val ∈ (D.partMap F).range := by
  obtain ⟨x,hx⟩ := x
  change proj p x ∈ _
  change x ∈ Algebra.adjoin ℤ (a.model.generators Set.univ) at hx
  induction hx using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with (⟨j,rfl⟩|⟨j,rfl⟩) | h
    · exact ⟨_,(a.proj_t j).symm⟩
    · exact a.proj_b j
    obtain ⟨w,_,hw⟩ := Set.mem_iUnion₂.mp h
    obtain ⟨b,c,d,e⟩ := QuaternionAlgebra.ext_iff.mp (a.proj_q w)
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨_,b.symm⟩
    · exact ⟨_,c.symm⟩
    · exact ⟨_,d.symm⟩
    · exact ⟨_,e.symm⟩
  | algebraMap z => exact ⟨z,by simp⟩
  | add _ _ _ _ b c => rw [map_add]; exact (D.partMap F).range.add_mem b c
  | mul _ _ _ _ b c => rw [map_mul]; exact (D.partMap F).range.mul_mem b c

variable (φ : a.model.ringB →+* D.partField F)
  (comm : ∀ b : a.model.ringB, D.partMap F (φ b) = proj p b.val)

include comm in
theorem send_t (j) : φ (a.model.param j) = D.tau F j :=
  (D.partMap F).injective ((comm _).trans (a.proj_t j))

include comm in
theorem send_q (w) :
    transport φ (a.model.liftQ w) = D.partCoord F (a.word w) := by
  apply transport_inj (D.partMap F).injective
  have h : transport (D.partMap F) (transport φ (a.model.liftQ w)) =
      transport (proj p) (transport a.model.ringB.val.toRingHom (a.model.liftQ w)) :=
    QuaternionAlgebra.ext (comm _) (comm _) (comm _) (comm _)
  rw [h,WordRing.liftQ_val,a.proj_q]

include comm in
theorem fractions (x : D.partField F) : ∃ b c, x = φ b / φ c := by
  apply range_fractions
  apply D.part_gen F _ _ _ x
  · intro j
    exact Subfield.subset_closure ⟨_,a.send_t φ comm j⟩
  · intro y
    obtain ⟨w,rfl⟩ := a.onto y
    change components (D.partCoord F (a.word w)) ⊆ _
    rw [← a.send_q φ comm w,components_sub]
    exact ⟨Subfield.subset_closure ⟨_,rfl⟩,Subfield.subset_closure ⟨_,rfl⟩,
      Subfield.subset_closure ⟨_,rfl⟩,Subfield.subset_closure ⟨_,rfl⟩⟩

def step : Both p ℕ := ((p : ℤ_[p]),a.real.h)
def dir (j : Fin r × Fin 3) : Both p ℕ :=
  (((dvd_pow_self _ (by omega : max 2 n ≠ 0)).trans (D.small j)).choose,
    fun k => a.real.v k j)

theorem factor (j) : a.model.t j = a.step * a.dir j := by
  apply Prod.ext
  · exact ((dvd_pow_self _ (by omega : max 2 n ≠ 0)).trans (D.small j)).choose_spec
  · rfl

include a in
theorem branch [Finite I] :
    FiniteDimensional D.base (D.partField F) ∧
    ∀ U ∈ 𝓝 (0 : Fin r × Fin 3 → ℝ), ∃ σ : D.partField F →+* ℝ,
      (fun j => σ (D.tau F j)) ∈ U := by
  obtain ⟨g,e⟩ := factor_ring ((proj p).comp a.model.ringB.val.toRingHom)
    (D.partMap F) a.in_range
  have gen := a.fractions g e
  have gp : AlgebraicIndependent ℤ (g ∘ a.model.param) := by
    let f : D.partField F →ₐ[ℤ] ℚ_[p] :=
      { toRingHom := D.partMap F, commutes' := by intro n; simp }
    apply AlgebraicIndependent.of_comp f
    have eq : f ∘ (g ∘ a.model.param) = D.zstar := funext fun j => e (a.model.param j)
    rw [eq]
    exact int_generic D.generic
  obtain ⟨small,ev⟩ := a.model.pointed.compare a.model.ringB.val.toRingHom (D.partMap F) g e
    gen gp a.step a.dir a.factor rfl a.real.hz (Eventually.of_forall a.real.pos) a.real.gen
    (tendsto_pi_nhds.mp a.real.vu) a.limits (Eventually.of_forall a.real.generic)
  refine ⟨a.model.pointed.finite g small (fun j => ⟨D.param j,a.send_t g e j⟩) gen,?_⟩
  intro U hU
  obtain ⟨k,⟨σ,hσ⟩,hu⟩ := (ev.and (a.real.t_limit.eventually hU)).exists
  have eq : (fun j => σ (D.tau F j)) = a.real.t k := by
    funext j
    rw [← a.send_t g e j]
    exact hσ _
  exact ⟨σ,eq.symm ▸ hu⟩

end Chief741.Data.Realization
