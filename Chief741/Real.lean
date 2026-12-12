import Chief741.Model
import Chief741.Pair
import Chief741.Generic
import Mathlib.Tactic.FunProp

noncomputable section
namespace Chief741
open scoped Quaternion
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {p : ℕ} [hp : Fact p.Prime]
def scale (p : ℕ) := Real.sqrt (disc p ℝ)
theorem disc_pos (p : ℕ) [hp : Fact p.Prime] : 0 < disc p ℝ := by
  have a : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  exact sub_pos.mpr (one_lt_pow₀ a (by decide : 3 ≠ 0))
theorem scale_pos (p : ℕ) [Fact p.Prime] : 0 < scale p := Real.sqrt_pos.2 (disc_pos _)
theorem scale_sq (p : ℕ) [Fact p.Prime] : scale p ^ 2 = disc p ℝ :=
  Real.sq_sqrt (disc_pos _).le

def hamilton (q : H p ℝ) : ℍ :=
  ⟨q.re,q.imI,scale p*q.imJ,scale p*q.imK⟩

theorem hamilton_mul (x y : H p ℝ) : hamilton (x*y) = hamilton x * hamilton y := by
  ext <;> simp [hamilton,Quaternion.mul_re,Quaternion.mul_imI,Quaternion.mul_imJ,
    Quaternion.mul_imK,← scale_sq p] <;> ring

theorem hamilton_inj : Function.Injective (hamilton (p := p)) := by
  intro x y e
  rw [Quaternion.ext_iff] at e
  rw [QuaternionAlgebra.ext_iff]
  exact ⟨e.1,e.2.1,mul_left_cancel₀ (scale_pos p).ne' e.2.2.1,
    mul_left_cancel₀ (scale_pos p).ne' e.2.2.2⟩

theorem hamilton_norm (q : H p ℝ) : Quaternion.normSq (hamilton q) = normForm q := by
  simp only [Quaternion.normSq_def',hamilton,normForm,mul_pow,scale_sq]
  ring

def asUnit (q : H p ℝ) (h : normForm q = 1) : SU2 :=
  ⟨hamilton q,by
    rw [mem_sphere_zero_iff_norm]
    have e := (hamilton_norm q).trans h
    rw [Quaternion.normSq_eq_norm_mul_self] at e
    nlinarith [norm_nonneg (hamilton q)]⟩

theorem quad_pos (p : ℕ) [Fact p.Prime] (v : Fin 3 → ℝ) : 0 < 1 + quad p v := by
  have := disc_pos p
  unfold quad
  positivity

def realMark (p : ℕ) [Fact p.Prime] (v : Fin 3 → ℝ) : SU2 :=
  asUnit (cayley p v) (chart_norm (mul_inv_cancel₀ (quad_pos p v).ne'))

private def pack (w x y z : ℝ) : ℍ := ⟨w,x,y,z⟩

private theorem continuous_mk {X : Type*} [TopologicalSpace X] {w x y z : X → ℝ}
    (a : Continuous w) (b : Continuous x) (c : Continuous y) (d : Continuous z) :
    Continuous (fun t => pack (w t) (x t) (y t) (z t)) := by
  let e : ℝ → ℝ → ℝ → ℝ → ℍ := fun u i j k => ⟨u,i,j,k⟩
  have h (t : X) : pack (w t) (x t) (y t) (z t) =
      w t • e 1 0 0 0 + x t • e 0 1 0 0 + y t • e 0 0 1 0 + z t • e 0 0 0 1 := by
    ext <;> simp [e,pack,Quaternion.add_re,Quaternion.add_imI,Quaternion.add_imJ,Quaternion.add_imK]
  simp_rw [h]
  exact (((a.smul continuous_const).add (b.smul continuous_const)).add
    (c.smul continuous_const)).add (d.smul continuous_const)

theorem realMark_continuous (p : ℕ) [Fact p.Prime] : Continuous (realMark p) := by
  have cn : Continuous (quad p (R := ℝ)) := by unfold quad; fun_prop
  have ci : Continuous (fun v : Fin 3 → ℝ => (1 + quad p v)⁻¹) :=
    (continuous_const.add cn).inv₀ fun v => (quad_pos p v).ne'
  apply Continuous.subtype_mk
  apply continuous_mk
  all_goals dsimp [hamilton,cayley,chart]; fun_prop

theorem mark_inverse (p : ℕ) [Fact p.Prime] (a : SU2) (ha : 1 + a.val.re ≠ 0) :
    a ∈ Set.range (realMark p) := by
  let w := a.val.re
  let x := a.val.imI
  let y := a.val.imJ
  let z := a.val.imK
  let l := scale p
  have ln := (scale_pos p).ne'
  have w0 : 1+w ≠ 0 := ha
  let v : Fin 3 → ℝ := ![x/(1+w),y/(l*(1+w)),z/(l*(1+w))]
  have n : w^2+x^2+y^2+z^2 = 1 := by
    change a.val.re^2 + a.val.imI^2 + a.val.imJ^2 + a.val.imK^2 = _
    rw [← Quaternion.normSq_def',Quaternion.normSq_eq_norm_mul_self,
      mem_sphere_zero_iff_norm.mp a.2,one_mul]
  have q : quad p v = (1-w)/(1+w) := by
    simp [quad,v,l,← scale_sq p]
    field_simp
    linear_combination (scale p)^2 * (1+w)^3 * n
  have inv : (1+quad p v)⁻¹ = (1+w)/2 := by
    rw [q]
    apply inv_eq_of_mul_eq_one_right
    field_simp
  refine ⟨v,Subtype.ext ?_⟩
  change hamilton (chart p v (1+quad p v)⁻¹) = a.val
  rw [inv]
  apply Quaternion.ext
  · change (1-quad p v)*((1+w)/2) = w
    rw [q]; field_simp
  · change 2*(x/(1+w))*((1+w)/2) = x
    field_simp
  · change l * (2*(y/(l*(1+w)))*((1+w)/2)) = y
    unfold l; field_simp; ring
  · change l * (2*(z/(l*(1+w)))*((1+w)/2)) = z
    unfold l; field_simp; ring

theorem realMark_dense (p : ℕ) [Fact p.Prime] : DenseRange (realMark p) := by
  intro a
  by_cases e : 1 + a.val.re = 0
  · let f := fun t : ℝ => -(realMark p ![t,0,0])
    have c : Continuous f := by
      apply Continuous.neg
      apply (realMark_continuous p).comp
      apply continuous_pi
      intro i
      fin_cases i <;> simp <;> fun_prop
    have a0 : a = f 0 := by
      have w : a.val.re = -1 := by linarith
      have n : Quaternion.normSq a.val = 1 := by
        rw [Quaternion.normSq_eq_norm_mul_self,mem_sphere_zero_iff_norm.mp a.2,one_mul]
      rw [Quaternion.normSq_def',w] at n
      have x : a.val.imI = 0 := by nlinarith [sq_nonneg a.val.imJ,sq_nonneg a.val.imK]
      have y : a.val.imJ = 0 := by nlinarith [sq_nonneg a.val.imI,sq_nonneg a.val.imK]
      have z : a.val.imK = 0 := by nlinarith [sq_nonneg a.val.imI,sq_nonneg a.val.imJ]
      apply Subtype.ext
      change a.val = -(hamilton (cayley p ![0,0,0]))
      ext <;> simp [hamilton,cayley,chart,quad,w,x,y,z]
    have sub : f '' ({0}ᶜ : Set ℝ) ⊆ Set.range (realMark p) := by
      rintro _ ⟨t,ht,rfl⟩
      apply mark_inverse
      change 1 + (-hamilton (cayley p ![t,0,0])).re ≠ 0
      have pos : 0 < 1 + t^2 := by positivity
      have ne : t ≠ 0 := ht
      simp [hamilton,cayley,chart,quad]
      field_simp
      nlinarith [sq_pos_of_ne_zero ne]
    rw [a0]
    exact closure_mono sub (image_closure_subset_closure_image c
      (Set.mem_image_of_mem f ((dense_compl_singleton (0:ℝ)) 0)))
  exact subset_closure (mark_inverse p a e)

def realTuple (p : ℕ) [Fact p.Prime] {I : Type*} (z : I × Fin 3 → ℝ) : I → SU2 :=
  fun i => realMark p (fun j => z (i,j))

theorem dense_realTuple (p : ℕ) [Fact p.Prime] (I : Type*) [Fintype I] :
    Dense (realTuple p '' {z : I × Fin 3 → ℝ | AlgebraicIndependent ℚ z}) := by
  have c : Continuous (realTuple p (I := I)) := continuous_pi fun i =>
    (realMark_continuous p).comp (continuous_pi fun j => continuous_apply (i,j))
  have d : DenseRange (realTuple p (I := I)) := by
    let m := fun _ : I => realMark p
    have dm : DenseRange (Pi.map m) := DenseRange.piMap (fun _ => realMark_dense p)
    have e : Set.range (Pi.map m) ⊆ Set.range (realTuple p (I := I)) := by
      rintro _ ⟨v,rfl⟩
      exact ⟨Function.uncurry v,rfl⟩
    exact Dense.mono e dm
  exact d.dense_image c (generic_dense ℝ _)

end Chief741
