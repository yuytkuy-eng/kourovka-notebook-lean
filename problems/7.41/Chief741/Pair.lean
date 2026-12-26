import Chief741.Simple
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

noncomputable section
namespace Chief741
open Subgroup
open scoped Quaternion

/-- SU(2) in the unit Hamilton quaternion model used in §§3 and 6. -/
abbrev SU2 : Type := ↥(Metric.sphere (0 : ℍ) 1)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

def Relations {G : Type*} [Group G] (x y : G) : Prop :=
  x ^ 4 = 1 ∧ x ^ 2 = y ^ 3 ∧ (x*y) ^ 5 = 1

theorem Relations.map {G S : Type*} [Group G] [Group S] {x y : G}
    (h : Relations x y) (f : G →* S) : Relations (f x) (f y) := by
  unfold Relations
  rw [← map_mul,← map_pow,← map_pow,← map_pow,← map_pow,h.1,h.2.1,h.2.2,map_one]
  exact ⟨rfl,rfl,rfl⟩

theorem Relations.trivial {G : Type*} [CommGroup G] {x y : G} (h : Relations x y) :
    x = 1 ∧ y = 1 := by
  obtain ⟨hx,e,hxy⟩ := h
  have u : (x*y)^12 = 1 := by
    rw [mul_pow,show 12 = 4 * 3 by decide,pow_mul,hx,one_pow,one_mul,
        show 4 * 3 = 3 * 4 by decide,pow_mul,← e,← pow_mul,
        show 2 * 4 = 4 * 2 by decide,pow_mul,hx,one_pow]
  have a : (x*y)^2 = 1 := by
    rw [show 12 = 5 * 2 + 2 by decide,pow_add,pow_mul,hxy,one_pow,one_mul] at u
    exact u
  rw [show 5 = 2 * 2 + 1 by decide,pow_add,pow_mul,a,one_pow,one_mul,pow_one] at hxy
  have b := congrArg (fun z : G => z ^ 3) hxy
  change (x*y)^3 = 1^3 at b
  rw [one_pow,mul_pow,← e,← pow_add,show 3 + 2 = 4 + 1 by decide,pow_succ,hx,one_mul] at b
  exact ⟨b,by rwa [b,one_mul] at hxy⟩

theorem pair_perfect {G : Type*} [Group G] {x y : G} (h : Relations x y) :
    let H := closure ({x,y} : Set G)
    H ≤ ⁅H,H⁆ := by
  let H := closure ({x,y} : Set G)
  let a : H := ⟨x,subset_closure (by simp)⟩
  let b : H := ⟨y,subset_closure (by simp)⟩
  have e : Relations a b :=
    ⟨Subtype.ext h.1,Subtype.ext h.2.1,Subtype.ext h.2.2⟩
  have v := (e.map Abelianization.of).trivial
  have m (g : H) (hg : Abelianization.of g = 1) : g.val ∈ ⁅H,H⁆ := by
    rw [← map_subtype_commutator,← Abelianization.ker_of]
    exact ⟨g,hg,rfl⟩
  apply (closure_le _).mpr
  exact Set.insert_subset (m a v.1) (Set.singleton_subset_iff.mpr (m b v.2))

private theorem fifth {R : Type*} [Ring R] (q l : R)
    (h : q*q = -(l*q) - 1) (e : l*l = l+1) : q^5 = 1 := by
  have a : q^3 = l*q + l := by
    rw [pow_succ,sq,h,sub_mul,neg_mul,mul_assoc,h,mul_sub,mul_neg,← mul_assoc,e]
    noncomm_ring
  have b : q^4 = -q - l := by
    rw [pow_succ,a,add_mul,mul_assoc,h,mul_sub,mul_neg,← mul_assoc,e]
    noncomm_ring
  rw [pow_succ,b,sub_mul,neg_mul,h]
  noncomm_ring

private theorem qsq (q : ℍ) (h : Quaternion.normSq q = 1) :
    q*q = (↑(2*q.re) : ℍ)*q - 1 := by
  have k := Quaternion.star_mul_self q
  rw [Quaternion.star_eq_two_re_sub,sub_mul,h,Quaternion.coe_one] at k
  calc
    _ = (↑(2*q.re) : ℍ)*q - ((↑(2*q.re) : ℍ)*q - q*q) := by abel
    _ = _ := by rw [k]

private theorem sphere_of_normSq (q : ℍ) (h : Quaternion.normSq q = 1) : q ∈ Metric.sphere (0 : ℍ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

/-- The binary icosahedral pair of §6, using λ⁻¹ = λ − 1. -/
theorem perfect_pair : ∃ x y : SU2, x ≠ 1 ∧ Relations x y := by
  let l := (1 + Real.sqrt 5)/2
  have e : l*l = l+1 := by
    unfold l
    nlinarith [Real.sq_sqrt (show (5:ℝ) ≥ 0 by norm_num)]
  let a : ℍ := ⟨0,1,0,0⟩
  let b : ℍ := ⟨1/2,l/2,(l-1)/2,0⟩
  have na : Quaternion.normSq a = 1 := by norm_num [Quaternion.normSq_def',a]
  have nb : Quaternion.normSq b = 1 := by
    rw [Quaternion.normSq_def']
    dsimp [b]
    linear_combination e / 2
  have aa : a*a = -1 := by
    rw [qsq _ na]
    simp [a]
  have bb : b*b = b - 1 := by
    rw [qsq _ nb,show 2*b.re = 1 by norm_num [b],Quaternion.coe_one,one_mul]
  have u : a^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,sq a,aa]; simp
  have v : a^2 = b^3 := by
    rw [sq,aa,pow_succ,sq,bb,sub_mul,bb,one_mul]
    abel
  have w : (a*b)^5 = 1 := by
    apply fifth (a*b) (↑l : ℍ)
    · rw [qsq _ (by rw [map_mul,na,nb,mul_one]),show 2*(a*b).re = -l by
        simp [a,b,Quaternion.mul_re]; ring,Quaternion.coe_neg,neg_mul]
    · rw [← Quaternion.coe_mul,e,Quaternion.coe_add,Quaternion.coe_one]
  refine ⟨⟨a,sphere_of_normSq _ na⟩,⟨b,sphere_of_normSq _ nb⟩,?_,
    Subtype.ext u,Subtype.ext v,Subtype.ext w⟩
  intro k
  have bad := congrArg (fun z : SU2 => z.val.re) k
  exact zero_ne_one (α := ℝ) bad

end Chief741
