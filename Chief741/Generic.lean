import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.ProperSpace

noncomputable section
namespace Chief741
open Set Polynomial
open scoped Topology

private theorem count_fs (I R : Type*) [Countable I] [Zero R] [Countable R] :
    Countable (I →₀ R) := by
  classical
  let f : (I →₀ R) → Σ s : Finset I, s → R := fun a => ⟨a.support,fun i => a i⟩
  let g : (Σ s : Finset I, s → R) → I → R :=
    fun x i => if hi : i ∈ x.1 then x.2 ⟨i,hi⟩ else 0
  have h (a : I →₀ R) : g (f a) = a := by
    ext i
    by_cases e : a i = 0 <;> simp [g,f,Finsupp.mem_support_iff,e]
  have inj : Function.Injective f := by
    intro a b e
    exact DFunLike.ext' ((h a).symm.trans ((congrArg g e).trans (h b)))
  exact inj.countable

variable {F I : Type*} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]

private theorem dense_trans (x : I → F) (s : Set I) (hs : s.Finite) :
    Dense {z : F | Transcendental (Algebra.adjoin ℚ (x '' s)) z} := by
  classical
  haveI : Finite s := hs
  let A := Algebra.adjoin ℚ (x '' s)
  haveI : Countable A := by
    haveI : Countable (s →₀ ℕ) := count_fs _ _
    haveI : Countable (MvPolynomial s ℚ) := count_fs (s →₀ ℕ) ℚ
    unfold A
    rw [Set.image_eq_range,Algebra.adjoin_range_eq_range_aeval]
    exact (Set.countable_range _).to_subtype
  haveI : Countable (Polynomial A) :=
    haveI : Countable (AddMonoidAlgebra A ℕ) := count_fs ℕ A
    (Polynomial.toFinsupp_injective (R := A)).countable
  let bad := {z : F | IsAlgebraic A z}
  have c : bad.Countable := by
    refine (Set.countable_iUnion fun p : Polynomial A => (p.aroots F).finite_toSet.countable).mono ?_
    rintro z ⟨p,hp,k⟩
    exact Set.mem_iUnion.mpr ⟨p,Polynomial.mem_aroots.mpr ⟨hp,k⟩⟩
  haveI := c.to_subtype
  have d : Dense (⋂ z : bad, ({z.val}ᶜ : Set F)) :=
    dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton) fun z =>
      dense_compl_singleton z.val
  exact d.mono fun y hy h => (show y ∉ ({y} : Set F) from Set.mem_iInter.mp hy (⟨y,h⟩ : bad)) rfl

/-- Over both ℚₚ and ℝ one can choose a generic point in any finite product of balls. -/
theorem generic_dense (F I : Type*) [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    [Fintype I] : Dense {z : I → F | AlgebraicIndependent ℚ z} := by
  classical
  apply Metric.dense_iff.mpr
  intro x r hr
  have build (s : Finset I) :
      ∃ y : I → F, (∀ i, dist (y i) (x i) < r) ∧ AlgebraicIndepOn ℚ y (s : Set I) := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨x,fun _ => by simpa using hr,?_⟩
      rw [Finset.coe_empty]
      exact algebraicIndependent_empty_type
    | @insert i s hi ih =>
      obtain ⟨y,hy,ind⟩ := ih
      obtain ⟨z,hz,t⟩ := Metric.dense_iff.mp (dense_trans y s s.finite_toSet) (x i) r hr
      let w := Function.update y i z
      have hw (j) (hj : j ∈ (s : Set I)) : w j = y j :=
        Function.update_of_ne (by rintro rfl; exact hi hj) _ _
      have e : AlgebraicIndepOn ℚ w (s : Set I) := by
        unfold AlgebraicIndepOn at *
        have eq : (fun j : (s : Set I) => w j) = (fun j : (s : Set I) => y j) :=
          funext fun j => hw j j.2
        rwa [eq]
      refine ⟨w,?_,?_⟩
      · intro j
        by_cases a : j = i
        · subst j; simpa [w] using Metric.mem_ball.mp hz
        · simpa [w,a] using hy j
      · rw [Finset.coe_insert]
        apply e.insert
        rw [Set.image_congr hw,show w i = z from Function.update_self _ _ _]
        exact t
  obtain ⟨y,h,ind⟩ := build Finset.univ
  rw [Finset.coe_univ] at ind
  exact ⟨y,Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr h),
    (algebraicIndependent_equiv (Equiv.Set.univ I)).mp ind⟩

/-- Lemma 4.2 for the rational function field itself. -/
theorem base_embedding {A B : Type*} [Field A] [Field B] [CharZero A] [CharZero B]
    {x : I → A} {y : I → B} (hx : AlgebraicIndependent ℚ x) (hy : AlgebraicIndependent ℚ y) :
    ∃ σ : IntermediateField.adjoin ℚ (range x) →+* B, ∀ i,
      σ ⟨x i,IntermediateField.subset_adjoin ℚ _ (mem_range_self i)⟩ = y i := by
  let e := hx.aevalEquivField.symm.trans hy.aevalEquivField
  refine ⟨(IntermediateField.val _).toRingHom.comp e.toRingEquiv.toRingHom,?_⟩
  intro i
  let t := algebraMap (MvPolynomial I ℚ) (FractionRing (MvPolynomial I ℚ)) (MvPolynomial.X i)
  have ex : (⟨x i,IntermediateField.subset_adjoin ℚ (range x) (mem_range_self i)⟩ :
      IntermediateField.adjoin ℚ (range x)) = hx.aevalEquivField t := by
    apply Subtype.ext
    unfold t
    rw [hx.aevalEquivField_algebraMap_apply_coe,MvPolynomial.aeval_X]
  rw [ex]
  change (hy.aevalEquivField (hx.aevalEquivField.symm (hx.aevalEquivField t)) : B) = _
  rw [AlgEquiv.symm_apply_apply]
  simpa only [MvPolynomial.aeval_X] using
    hy.aevalEquivField_algebraMap_apply_coe (MvPolynomial.X i)

theorem generic_padic (p k : ℕ) [hp : Fact p.Prime] (I : Type*) [Fintype I] :
    ∃ z : I → ℤ_[p], (∀ i, (p : ℤ_[p])^k ∣ z i) ∧
      AlgebraicIndependent ℚ (fun i => (z i : ℚ_[p])) := by
  have pp : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  let r := min 1 ((p : ℝ)^(-(k:ℤ)))
  have hr : 0 < r := lt_min zero_lt_one (zpow_pos pp _)
  obtain ⟨x,hx,a⟩ := Metric.dense_iff.mp (generic_dense ℚ_[p] I) 0 r hr
  have h (i) : ‖x i‖ < r := by simpa using (dist_pi_lt_iff hr).mp (Metric.mem_ball.mp hx) i
  let z : I → ℤ_[p] := fun i => ⟨x i,(h i).le.trans (min_le_left _ _)⟩
  refine ⟨z,fun i => ?_,a⟩
  rw [← Ideal.mem_span_singleton,← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact (h i).le.trans (min_le_right _ _)

end Chief741
