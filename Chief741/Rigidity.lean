import Chief741.Unramified
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.Order.Filter.Basic

noncomputable section
namespace Chief741.Pointed
open Algebra
set_option maxHeartbeats 800000
variable {B J : Type*} [CommRing B] {t : J → B}
  {E : Type*} [Field E] {A : Type*} [CommRing A] [IsDomain A]

/-- A prime contained in the kernel of a generic small point equals that kernel.
We work over the integral polynomial ring so no choice of denominators is needed. -/
theorem rigid (s : Pointed t) (φ : B →+* E)
    
    (u : A →+* B) (hu : Function.Injective (φ.comp u)) (ht : ∀ j, t j ∈ u.range)
    (P : Ideal B) [P.IsPrime] (small : ∀ b ∈ Ideal.span (Set.range t), b - 1 ∉ P)
    (le : P ≤ RingHom.ker φ) : RingHom.ker φ ≤ P := by
  classical
  let R := B ⧸ P
  let π := Ideal.Quotient.mk P
  let g : R →+* E := Ideal.Quotient.lift P φ fun _ h => RingHom.mem_ker.mp (le h)
  have toφ (x : B) : g (π x) = φ x := rfl
  let a : A →+* R := π.comp u
  have ha : Function.Injective a := fun _ _ h => hu (congrArg g h)
  let K := FractionRing A
  let L := FractionRing R
  let j := algebraMap R L
  have hj : Function.Injective j := IsFractionRing.injective R L
  letI : SMul R L := (inferInstance : Algebra R L).toSMul
  letI : SMul A K := (inferInstance : Algebra A K).toSMul
  letI : Algebra A R := a.toAlgebra
  letI : Algebra A L := (j.comp a).toAlgebra
  letI : SMul A L := (inferInstance : Algebra A L).toSMul
  haveI : IsScalarTower A R L := IsScalarTower.of_algebraMap_eq (R := A) (S := R) (A := L) fun _ => rfl
  have inj : Function.Injective (j.comp a) := hj.comp ha
  let f : K →+* L := IsFractionRing.lift inj
  letI : Algebra K L := f.toAlgebra
  have e (b : A) : f (algebraMap A K b) = j (a b) := IsFractionRing.lift_algebraMap inj b
  haveI : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun b => (e b).symm
  haveI : FiniteDimensional K L := by
    apply s.finite (j.comp π)
    · intro b hb eq
      have h : π b = 1 := hj (eq.trans (map_one j).symm)
      exact small b hb (Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_one,show Ideal.Quotient.mk P b = 1 from h,sub_self]))
    · intro i
      obtain ⟨b,hb⟩ := ht i
      exact ⟨algebraMap A K b,by rw [← hb]; exact (e b).symm⟩
    · intro x
      obtain ⟨b,c,_,hx⟩ := IsFractionRing.div_surjective (A := R) x
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective c
      exact ⟨b,c,hx.symm⟩
  haveI : Algebra.IsAlgebraic A K := IsLocalization.isAlgebraic K (nonZeroDivisors A)
  haveI : Algebra.IsAlgebraic A L := Algebra.IsAlgebraic.trans A K L
  intro x hx
  by_contra bad
  have nz : π x ≠ 0 := fun h => bad (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have alg : IsAlgebraic A (π x) := (isAlgebraic_algebraMap_iff (R := A) hj).mp
    (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨b,hb,y,hy⟩ := alg.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero nz)
  apply hb
  apply hu
  change g (algebraMap A R b) = _
  rw [hy,map_mul,toφ,RingHom.mem_ker.mp hx,zero_mul,map_zero]

open Filter

theorem rigid_generic (s : Pointed t) (φ : B →+* E)
    (hu : AlgebraicIndependent ℤ (φ ∘ t))
    (P : Ideal B) [P.IsPrime] (small : ∀ b ∈ Ideal.span (Set.range t), b - 1 ∉ P)
    (le : P ≤ RingHom.ker φ) : RingHom.ker φ ≤ P := by
  let u := (MvPolynomial.aeval t : MvPolynomial J ℤ →ₐ[ℤ] B).toRingHom
  have h : φ.comp u = (MvPolynomial.aeval (φ ∘ t) : MvPolynomial J ℤ →ₐ[ℤ] E).toRingHom := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    intro j
    simp [u]
  apply s.rigid φ u (by rw [h]; exact hu) _ P small le
  exact fun j => ⟨MvPolynomial.X j,MvPolynomial.aeval_X t j⟩

/-- A relation at the p-adic point holds on a tail of real specializations
provided each nonzero p-adic value stays nonzero eventually. -/
theorem eventually_ker {ι : Type*} {l : Filter ι} [l.NeBot] (s : Pointed t)
    (φ : B →+* E) (hu : AlgebraicIndependent ℤ (φ ∘ t))
    (small : ∀ b ∈ Ideal.span (Set.range t), b - 1 ∉ RingHom.ker φ)
    {R : Type*} [Field R] (e : ι → B →+* R)
    (nz : ∀ b : B, φ b ≠ 0 → ∀ᶠ i in l, e i b ≠ 0) :
    ∀ᶠ i in l, RingHom.ker φ ≤ RingHom.ker (e i) := by
  have rel (b : B) (hb : b ∈ RingHom.ker φ) : ∀ᶠ i in l, e i b = 0 := by
    by_contra bad
    have freq := not_eventually.mp bad
    let M : Submonoid B :=
      { carrier := {x | ∀ᶠ i in l, e i b ≠ 0 → e i x ≠ 0}
        one_mem' := Eventually.of_forall fun i _ => by simp
        mul_mem' := by
          intro x y hx hy
          exact (hx.and hy).mono fun i hi h => by rw [map_mul]; exact mul_ne_zero (hi.1 h) (hi.2 h) }
    have dis : Disjoint ((⊥ : Ideal B) : Set B) (M : Set B) := by
      apply Set.disjoint_left.mpr
      intro x hx h
      have ex : x = 0 := hx
      obtain ⟨i,hi,hm⟩ := (freq.and_eventually (show ∀ᶠ i in l, e i b ≠ 0 → e i x ≠ 0 from h)).exists
      exact hm hi (by rw [ex,map_zero])
    obtain ⟨P,hP,_,d⟩ := Ideal.exists_le_prime_disjoint ⊥ M dis
    have le : P ≤ RingHom.ker φ := by
      intro x hx
      apply RingHom.mem_ker.mpr
      by_contra h
      exact Set.disjoint_left.mp d hx ((nz x h).mono fun _ hi _ => hi)
    exact Set.disjoint_left.mp d (s.rigid_generic φ hu P (fun b h k => small b h (le k)) le hb)
      (Eventually.of_forall fun _ a => a)
  letI := s.fg
  haveI := FiniteType.isNoetherianRing ℤ B
  obtain ⟨v,hv⟩ := IsNoetherian.noetherian (RingHom.ker φ)
  filter_upwards [(eventually_all_finset v (p := fun b i => e i b = 0)).mpr
    (fun b h => rel b (by rw [← hv]; exact Submodule.subset_span h))] with i hi
  rw [← hv]
  exact Submodule.span_le.mpr fun b h => RingHom.mem_ker.mpr (hi b h)

end Chief741.Pointed
