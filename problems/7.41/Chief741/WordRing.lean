import Chief741.Unramified
import Chief741.Model
import Chief741.Words

noncomputable section
namespace Chief741
open Subgroup
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]
  {I J : Type*}

@[simp] theorem transport_one (f : R →+* S) :
    transport (p := p) f 1 = 1 := by ext <;> simp [transport,QuaternionAlgebra.one_re,QuaternionAlgebra.one_imI,
      QuaternionAlgebra.one_imJ,QuaternionAlgebra.one_imK]

def components (q : H p R) : Set R := {q.re,q.imI,q.imJ,q.imK}

theorem components_sub {q : H p R} {s : Set R} :
    components q ⊆ s ↔ q.re ∈ s ∧ q.imI ∈ s ∧ q.imJ ∈ s ∧ q.imK ∈ s := by
  simp only [components,Set.insert_subset_iff,Set.singleton_subset_iff]

theorem components_finite (q : H p R) : (components q).Finite :=
  (((Set.finite_singleton _).insert _).insert _).insert _

theorem components_mul {q r : H p R} {A : Subalgebra ℤ R}
    (h : components q ⊆ A) (k : components r ⊆ A) : components (q*r) ⊆ A := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := components_sub.mp h
  obtain ⟨k₁,k₂,k₃,k₄⟩ := components_sub.mp k
  let x : H p A := ⟨⟨_,h₁⟩,⟨_,h₂⟩,⟨_,h₃⟩,⟨_,h₄⟩⟩
  let y : H p A := ⟨⟨_,k₁⟩,⟨_,k₂⟩,⟨_,k₃⟩,⟨_,k₄⟩⟩
  change components (transport A.val.toRingHom x * transport A.val.toRingHom y) ⊆ _
  rw [← transport_mul,components_sub]
  exact ⟨(x*y).re.2,(x*y).imI.2,(x*y).imJ.2,(x*y).imK.2⟩

theorem word_sub {M : Type*} [Monoid M] (q : Words I J → M) (one : q 1 = 1)
    (mul : ∀ x y, q (x*y) = q x * q y) (P : M → Prop) (p₁ : P 1)
    (pm : ∀ a b, P a → P b → P (a*b))
    (letter : ∀ j, P (q (FreeGroup.of j)) ∧ P (q (FreeGroup.of j)⁻¹)) :
    ∀ w, P (q w) := by
  intro w
  suffices P (q w) ∧ P (q w⁻¹) from this.1
  induction w using FreeGroup.induction_on with
  | C1 => simpa [one] using p₁
  | Cp j => exact letter j
  | Ci _ a => rw [inv_inv]; exact a.symm
  | Cm _ _ a b => rw [mul,mul_inv_rev,mul]; exact ⟨pm _ _ a.1 b.1,pm _ _ b.2 a.2⟩

/-- A simultaneous realization of one system over an arbitrary commutative ring.
The denominator inverses are recorded, so the model is integral over ℤ at 0. -/
structure WordRing (p : ℕ) (R I J : Type*) [CommRing R] where
  t : J × Fin 3 → R
  b : J → R
  q : Words I J → H p R
  one : q 1 = 1
  mul : ∀ x y, q (x*y) = q x * q y
  den : ∀ j, (1+quad p (fun k => t (j,k))) * b j = 1
  const : ∀ j, q (FreeGroup.of (.inr j)) = chart p (fun k => t (j,k)) (b j)
  fixed : ∀ i, ∃ w : laws I J, q (FreeGroup.of (.inl i)) = q w

namespace WordRing
variable (d : WordRing p R I J)

def generators (s : Set (Words I J)) :=
  (Set.range d.t ∪ Set.range d.b) ∪ ⋃ w ∈ s, components (d.q w)

abbrev ringB := Algebra.adjoin ℤ (d.generators Set.univ)

theorem tm (j) : d.t j ∈ d.ringB := Algebra.subset_adjoin (.inl (.inl ⟨j,rfl⟩))
theorem bm (j) : d.b j ∈ d.ringB := Algebra.subset_adjoin (.inl (.inr ⟨j,rfl⟩))
theorem qm (w) : components (d.q w) ⊆ d.ringB :=
  fun _ h => Algebra.subset_adjoin (.inr (Set.mem_biUnion (Set.mem_univ w) h))

theorem fg [Finite I] [Finite J] : Algebra.FiniteType ℤ d.ringB := by
  let s := Set.range (FreeGroup.of : I ⊕ J → Words I J) ∪
    Set.range (fun j : I ⊕ J => (FreeGroup.of j)⁻¹)
  have fs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
  have ft : (d.generators s).Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union
      (fs.biUnion (fun w _ => components_finite _))
  let A := Algebra.adjoin ℤ (d.generators s)
  have sub (w) (h : w ∈ s) : components (d.q w) ⊆ A :=
    fun _ k => Algebra.subset_adjoin (.inr (Set.mem_biUnion h k))
  have all (w) : components (d.q w) ⊆ A := by
    apply word_sub d.q d.one d.mul (fun a => components a ⊆ A) _ (fun _ _ => components_mul) _ w
    · rw [components_sub]; exact ⟨A.one_mem,A.zero_mem,A.zero_mem,A.zero_mem⟩
    · exact fun j => ⟨sub _ (.inl ⟨j,rfl⟩),sub _ (.inr ⟨j,rfl⟩)⟩
  refine d.ringB.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨_,ft,le_antisymm
    (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)⟩)
  · rintro x (h|h)
    · exact Algebra.subset_adjoin (.inl h)
    obtain ⟨w,_,hw⟩ := Set.mem_iUnion₂.mp h
    exact d.qm w hw
  · rintro x (h|h)
    · exact Algebra.subset_adjoin (.inl h)
    obtain ⟨w,_,hw⟩ := Set.mem_iUnion₂.mp h
    exact all w hw

def param (j : J × Fin 3) : d.ringB := ⟨_,d.tm j⟩
def denom (j : J) : d.ringB := ⟨_,d.bm j⟩
def liftQ (w : Words I J) : H p d.ringB :=
  let m := components_sub.mp (d.qm w)
  ⟨⟨_,m.1⟩,⟨_,m.2.1⟩,⟨_,m.2.2.1⟩,⟨_,m.2.2.2⟩⟩

theorem liftQ_val (w) : transport d.ringB.val.toRingHom (d.liftQ w) = d.q w := rfl

theorem liftQ_mul (x y) : d.liftQ (x*y) = d.liftQ x * d.liftQ y := by
  apply transport_inj (f := d.ringB.val.toRingHom) Subtype.val_injective
  rw [transport_mul,liftQ_val,liftQ_val,liftQ_val,d.mul]

theorem liftQ_one : d.liftQ 1 = 1 := by
  apply transport_inj (f := d.ringB.val.toRingHom) Subtype.val_injective
  rw [liftQ_val,d.one,transport_one]


theorem liftQ_const (j) : d.liftQ (FreeGroup.of (.inr j)) =
    chart p (fun k => d.param (j,k)) (d.denom j) := by
  apply transport_inj (f := d.ringB.val.toRingHom) Subtype.val_injective
  rw [liftQ_val,d.const,chart_map]
  rfl

theorem liftQ_den (j) : (1+quad p (fun k => d.param (j,k))) * d.denom j = 1 := by
  apply Subtype.ext
  change d.ringB.val.toRingHom ((1+quad p (fun k => d.param (j,k))) * d.denom j) = 1
  rw [map_mul,map_add,map_one,quad_map]
  exact d.den j

theorem reduced (f : d.ringB →+* S) (zero : ∀ j, f (d.param j) = 0) :
    (∀ j, f (d.denom j) = 1) ∧ (∀ w, transport f (d.liftQ w) = 1) := by
  have den (j) : f (d.denom j) = 1 := by
    have e := congrArg f (d.liftQ_den j)
    simpa [quad,zero] using e
  let a := fun w => transport f (d.liftQ w)
  have one : a 1 = 1 := by simp [a,d.liftQ_one]
  have mul (x y) : a (x*y) = a x * a y := by simp [a,liftQ_mul,transport_mul]
  have inv (x) (h : a x = 1) : a x⁻¹ = 1 := by
    simpa only [mul,h,one_mul] using (show a (x * x⁻¹) = 1 by rw [mul_inv_cancel,one])
  have const (j) : a (FreeGroup.of (.inr j)) = 1 := by
    simp only [a,liftQ_const,chart_map,den]
    ext <;> simp [chart,quad,zero,Function.comp_def,QuaternionAlgebra.one_re,
      QuaternionAlgebra.one_imI,QuaternionAlgebra.one_imJ,QuaternionAlgebra.one_imK]
  have kill (s : Set (Words I J)) (hs : ∀ w ∈ s, a w = 1) :
      ∀ w ∈ closure s, a w = 1 := by
    intro w hw
    induction hw using closure_induction with
    | mem _ h => exact hs _ h
    | one => exact one
    | mul _ _ _ _ x y => rw [mul,x,y,one_mul]
    | inv _ _ h => exact inv _ h
  have c : ∀ w ∈ constants I J, a w = 1 := kill _ (by rintro _ ⟨j,rfl⟩; exact const j)
  have l : ∀ w ∈ laws I J, a w = 1 := by
    apply kill
    rintro _ ⟨g,_,b,hb,rfl⟩
    rw [mul,mul,c b hb,mul_one,← mul,mul_inv_cancel,one]
  have letters (j : I ⊕ J) : a (FreeGroup.of j) = 1 := by
    cases j with
    | inr j => exact const j
    | inl i =>
      obtain ⟨w,hw⟩ := d.fixed i
      have h : d.liftQ (FreeGroup.of (.inl i)) = d.liftQ w := by
        apply transport_inj (f := d.ringB.val.toRingHom) Subtype.val_injective
        exact hw
      exact (congrArg (transport f) h).trans (l _ w.2)
  exact ⟨den,word_sub a one mul (fun x => x = 1) rfl (by rintro _ _ rfl rfl; simp)
    fun j => ⟨letters j,inv _ (letters j)⟩⟩

theorem pointed [Finite I] [Finite J] : Pointed d.param := by
  refine ⟨d.fg,?_⟩
  let M := Ideal.span (Set.range d.param)
  let f := Ideal.Quotient.mk M
  have zero (j) : f (d.param j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j))
  obtain ⟨den,coord⟩ := d.reduced f zero
  intro b
  suffices ∃ n : ℤ, f b = n by
    obtain ⟨n,h⟩ := this
    exact ⟨n,Ideal.Quotient.eq.mp (h.trans (map_intCast f n).symm)⟩
  have hb : b ∈ Algebra.adjoin ℤ ((Subtype.val : d.ringB → R) ⁻¹' d.generators Set.univ) := by
    rw [Algebra.adjoin_adjoin_coe_preimage]; trivial
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    change x.val ∈ d.generators Set.univ at hx
    rcases hx with (⟨j,h⟩ | ⟨j,h⟩) | h
    · rw [show x = d.param j from Subtype.ext h.symm]
      exact ⟨0,by simp [zero]⟩
    · rw [show x = d.denom j from Subtype.ext h.symm]
      exact ⟨1,by simp [den]⟩
    · obtain ⟨w,_,hw⟩ := Set.mem_iUnion₂.mp h
      obtain ⟨a,b,c,e⟩ := QuaternionAlgebra.ext_iff.mp (coord w)
      rcases hw with h|h|h|h
      · rw [show x = (d.liftQ w).re from Subtype.ext h]
        exact ⟨1,by rw [Int.cast_one]; exact a⟩
      · rw [show x = (d.liftQ w).imI from Subtype.ext h]
        exact ⟨0,by rw [Int.cast_zero]; exact b⟩
      · rw [show x = (d.liftQ w).imJ from Subtype.ext h]
        exact ⟨0,by rw [Int.cast_zero]; exact c⟩
      · rw [show x = (d.liftQ w).imK from Subtype.ext h]
        exact ⟨0,by rw [Int.cast_zero]; exact e⟩
  | algebraMap z => exact ⟨z,by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨n,h⟩ := a
    obtain ⟨m,k⟩ := b
    exact ⟨n+m,by rw [map_add,h,k,Int.cast_add]⟩
  | mul _ _ _ _ a b =>
    obtain ⟨n,h⟩ := a
    obtain ⟨m,k⟩ := b
    exact ⟨n*m,by rw [map_mul,h,k,Int.cast_mul]⟩

end WordRing
end Chief741
