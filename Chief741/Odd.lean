import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The parity and compatibility arguments of Proposition 4.3 and §5. -/
noncomputable section
namespace Chief741
open Module Filter
open scoped ComplexConjugate

private theorem odd_fixed {α : Type*} (s : Finset α) (g : α → α)
    (inv : Function.Involutive g) (closed : ∀ x ∈ s, g x ∈ s) (odd : Odd s.card) :
    ∃ x ∈ s, g x = x := by
  by_contra! h
  have e : ∏ _ ∈ s, (-1 : ℤ) = 1 := by
    apply Finset.prod_involution (fun a _ => g a)
    · intros; norm_num
    · exact fun a ha _ => h a ha
    · exact closed
    · exact fun a _ => inv a
  rw [Finset.prod_const,odd.neg_one_pow] at e
  norm_num at e

private theorem unique_fixed_odd {α : Type*} [Fintype α] (g : α → α)
    (inv : Function.Involutive g) (u : ∃! x, g x = x) : Odd (Fintype.card α) := by
  classical
  obtain ⟨x,hx,ux⟩ := u
  have pos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨x⟩
  by_contra bad
  let s := Finset.univ.erase x
  have cl (y) (h : y ∈ s) : g y ∈ s := by
    exact Finset.mem_erase.mpr ⟨fun e => (Finset.mem_erase.mp h).1
      (inv.injective (e.trans hx.symm)),Finset.mem_univ _⟩
  have odd : Odd s.card := by
    rw [Nat.odd_iff] at bad ⊢
    simp only [s,Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    omega
  obtain ⟨y,hy,e⟩ := odd_fixed s g inv cl odd
  exact (Finset.mem_erase.mp hy).1 (ux y e)

section Parity
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K ℝ]
variable [Algebra K ℂ] (realBase : ∀ k : K, algebraMap K ℂ k = ↑(algebraMap K ℝ k))

private def conjugateAlg (realBase : ∀ k : K, algebraMap K ℂ k = ↑(algebraMap K ℝ k))
    (f : L →ₐ[K] ℂ) : L →ₐ[K] ℂ where
  toRingHom := (starRingEnd ℂ).comp f.toRingHom
  commutes' k := by
    change conj (f (algebraMap K L k)) = algebraMap K ℂ k
    rw [f.commutes,realBase k,Complex.conj_ofReal]

private theorem conj_inv : Function.Involutive (conjugateAlg (L := L) realBase) := by
  intro f
  ext x
  exact star_star (f x)

private def toRealAlg (f : L →ₐ[K] ℂ) (hf : conjugateAlg realBase f = f) : L →ₐ[K] ℝ where
  toFun x := (f x).re
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp
  map_mul' x y := by
    have h : conj (f x) = f x := DFunLike.congr_fun hf x
    simp [Complex.mul_re,Complex.conj_eq_iff_im.mp h]
  commutes' k := by simp [realBase]

include realBase in
private theorem fixed_unique_of_real_unique
    (u : ∃! _ : L →ₐ[K] ℝ, True) : ∃! f : L →ₐ[K] ℂ, conjugateAlg realBase f = f := by
  obtain ⟨g,_,ug⟩ := u
  let f : L →ₐ[K] ℂ :=
    { toRingHom := Complex.ofRealHom.comp g.toRingHom
      commutes' := by
        intro k
        change ↑(g (algebraMap K L k)) = algebraMap K ℂ k
        rw [g.commutes,realBase] }
  refine ⟨f,?_,?_⟩
  · ext x
    exact Complex.conj_ofReal (g x)
  · intro h e
    ext x
    have a : conj (h x) = h x := DFunLike.congr_fun e x
    have b : (h x).re = g x := DFunLike.congr_fun (ug (toRealAlg realBase h e) trivial) x
    exact (Complex.conj_eq_iff_re.mp a).symm.trans (congrArg Complex.ofReal b)

end Parity

variable (K L : Type*) [Field K] [Field L] [CharZero K] [Algebra K L]

/-- The parity step of Proposition 4.3 for a chosen real embedding of the base. -/
theorem odd_of_unique_real [FiniteDimensional K L] [Algebra K ℝ]
    (u : ∃! _ : L →ₐ[K] ℝ, True) : Odd (finrank K L) := by
  letI : Algebra K ℂ := (Complex.ofRealHom.comp (algebraMap K ℝ)).toAlgebra
  have r : ∀ k : K, algebraMap K ℂ k = ↑(algebraMap K ℝ k) := fun _ => rfl
  rw [← AlgHom.card K L ℂ]
  exact unique_fixed_odd _ (conj_inv r) (fixed_unique_of_real_unique r u)

/-- Every real embedding of K extends to a finite extension of odd degree. -/
theorem real_of_odd [FiniteDimensional K L] [Algebra K ℝ]
    (h : Odd (finrank K L)) : Nonempty (L →ₐ[K] ℝ) := by
  letI : Algebra K ℂ := (Complex.ofRealHom.comp (algebraMap K ℝ)).toAlgebra
  have r : ∀ k : K, algebraMap K ℂ k = ↑(algebraMap K ℝ k) := fun _ => rfl
  rw [← AlgHom.card K L ℂ,← Finset.card_univ] at h
  obtain ⟨f,_,e⟩ := odd_fixed _ _ (conj_inv r) (fun _ _ => Finset.mem_univ _) h
  exact ⟨toRealAlg r f e⟩

/-- Every finite tuple of elements lies in a finite odd-degree intermediate field. -/
def LocallyOdd : Prop :=
  ∀ s : Finset L, ∃ F : IntermediateField K L,
    (∀ x ∈ s, x ∈ F) ∧ FiniteDimensional K F ∧ Odd (finrank K F)

/-- Compactness on the finite sets of extensions, via an ultrafilter
containing every tail of the directed set of finite subsets. -/
theorem LocallyOdd.extend [Algebra K ℝ] (h : LocallyOdd K L) : Nonempty (L →ₐ[K] ℝ) := by
  classical
  choose F sub fd od using h
  have ex (s : Finset L) : Nonempty (F s →ₐ[K] ℝ) := by
    letI := fd s
    exact real_of_odd K (F s) (od s)
  let e := fun s => Classical.choice (ex s)
  let U := Ultrafilter.of (atTop : Filter (Finset L))
  have mem (x : L) : ∀ᶠ s in U, x ∈ F s := by
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le _)
    exact (eventually_ge_atTop ({x} : Finset L)).mono fun s hs =>
      sub s x (hs (Finset.mem_singleton_self x))
  have values (x : L) : ∃ y : ℝ, ∀ᶠ s in U, ∀ hx : x ∈ F s, e s ⟨x,hx⟩ = y := by
    let E := IntermediateField.adjoin K ({x} : Set L)
    have inc (s : Finset L) (hx : x ∈ F s) : E ≤ F s :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
    let x' : E := ⟨x,IntermediateField.subset_adjoin K _ (Set.mem_singleton x)⟩
    letI := fd {x}
    have le := inc {x} (sub _ x (Finset.mem_singleton_self _))
    haveI : FiniteDimensional K E := FiniteDimensional.of_injective
      (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
    have a : ∀ᶠ s in U, ∃ g : E →ₐ[K] ℝ, ∀ hx : x ∈ F s, e s ⟨x,hx⟩ = g x' :=
      (mem x).mono fun s hx => ⟨(e s).comp (IntermediateField.inclusion (inc s hx)),fun _ => rfl⟩
    obtain ⟨g,hg⟩ := (Ultrafilter.eventually_exists_iff (f := U)).mp a
    exact ⟨g x',hg⟩
  choose v hv using values
  refine ⟨{ toFun := v, map_one' := ?_, map_zero' := ?_, map_add' := ?_, map_mul' := ?_, commutes' := ?_ }⟩
  · obtain ⟨s,hs⟩ := (hv 1).exists
    exact (hs (F s).one_mem).symm.trans (map_one (e s))
  swap
  · obtain ⟨s,hs⟩ := (hv 0).exists
    exact (hs (F s).zero_mem).symm.trans (map_zero (e s))
  swap
  · intro x y
    obtain ⟨s,hx,hy,ax,ay,az⟩ := ((mem x).and ((mem y).and
      ((hv x).and ((hv y).and (hv (x+y)))))).exists
    exact (az ((F s).add_mem hx hy)).symm.trans
      ((map_add (e s) ⟨x,hx⟩ ⟨y,hy⟩).trans (congrArg₂ (· + ·) (ax hx) (ay hy)))
  · intro x y
    obtain ⟨s,hx,hy,ax,ay,az⟩ := ((mem x).and ((mem y).and
      ((hv x).and ((hv y).and (hv (x*y)))))).exists
    exact (az ((F s).mul_mem hx hy)).symm.trans
      ((map_mul (e s) ⟨x,hx⟩ ⟨y,hy⟩).trans (congrArg₂ (· * ·) (ax hx) (ay hy)))
  · intro k
    obtain ⟨s,hs⟩ := (hv (algebraMap K L k)).exists
    exact (hs ((F s).algebraMap_mem k)).symm.trans ((e s).commutes _)

end Chief741
