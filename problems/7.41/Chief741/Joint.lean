import Chief741.Integral
import Chief741.RealPath
import Chief741.Compare

noncomputable section
namespace Chief741
open Filter
open scoped Topology Quaternion
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {p n r : ℕ} [Fact p.Prime] {I : Type*}

def unscale (p : ℕ) (x : SU2) : H p ℝ :=
  ⟨x.val.re,x.val.imI,x.val.imJ / scale p,x.val.imK / scale p⟩

theorem unscale_eq (p : ℕ) [Fact p.Prime] (x : SU2) : hamilton (unscale p x) = x.val := by
  ext <;> simp [unscale,hamilton,mul_div_cancel₀ _ (scale_pos p).ne']

theorem unscale_mul (x y : SU2) : unscale p (x*y) = unscale p x * unscale p y := by
  apply hamilton_inj
  rw [hamilton_mul,unscale_eq,unscale_eq,unscale_eq]
  rfl

theorem unscale_mark (v : Fin 3 → ℝ) : unscale p (realMark p v) = cayley p v := by
  apply hamilton_inj
  rw [unscale_eq]
  rfl

def pairQ (x : H p ℤ_[p]) (y : ℕ → H p ℝ) : H p (Both p ℕ) :=
  ⟨(x.re,fun i => (y i).re),(x.imI,fun i => (y i).imI),
    (x.imJ,fun i => (y i).imJ),(x.imK,fun i => (y i).imK)⟩

theorem pairQ_pad (x : H p ℤ_[p]) (y : ℕ → H p ℝ) :
    transport (pad p ℕ) (pairQ x y) = x := rfl

theorem pairQ_real (x : H p ℤ_[p]) (y : ℕ → H p ℝ) (i : ℕ) :
    transport (atReal p i) (pairQ x y) = y i := rfl

theorem both_ext {a b : Both p ℕ} (h : pad p ℕ a = pad p ℕ b)
    (g : ∀ i, atReal p i a = atReal p i b) : a = b := Prod.ext h (funext g)

theorem pairQ_ext {x y : H p (Both p ℕ)} (h : transport (pad p ℕ) x = transport (pad p ℕ) y)
    (g : ∀ i, transport (atReal p i) x = transport (atReal p i) y) : x = y := by
  obtain ⟨a,b,c,d⟩ := QuaternionAlgebra.ext_iff.mp h
  have e (i) := QuaternionAlgebra.ext_iff.mp (g i)
  exact QuaternionAlgebra.ext (both_ext a fun i => (e i).1)
    (both_ext b fun i => (e i).2.1) (both_ext c fun i => (e i).2.2.1)
    (both_ext d fun i => (e i).2.2.2)

namespace Data
variable {D : Data p n r} {F : Subgroup D.group}

/-- Common word equations for a finite piece, and a sequence of real solutions. -/
structure Realization (D : Data p n r) (F : Subgroup D.group) (I : Type*) where
  piece : D.family F
  y : I → F
  w : I → laws I (Fin r)
  fixed : ∀ i, y i = ev y piece.inside (w i)
  onto : Function.Surjective (ev y piece.inside)
  real : RealPath p w

namespace Realization
variable (a : Realization D F I)

abbrev word (z : Words I (Fin r)) := ev a.y a.piece.inside z
def t (j : Fin r × Fin 3) : Both p ℕ := (D.z j,fun k => a.real.t k j)
def b (j : Fin r) : Both p ℕ := (D.inverse j,a.real.b j)
def q (z : Words I (Fin r)) : H p (Both p ℕ) :=
  pairQ (D.integral (a.word z).val) (fun k => unscale p (a.real.word z k))

theorem q_pad (z) : transport (pad p ℕ) (a.q z) = D.integral (a.word z).val := rfl
theorem q_real (z k) : transport (atReal p k) (a.q z) = unscale p (a.real.word z k) := rfl

def model : WordRing p (Both p ℕ) I (Fin r) where
  t := a.t
  b := a.b
  q := a.q
  one := by
    apply pairQ_ext
    · rw [q_pad]; simp [word,D.integral_one]
    · intro k
      rw [q_real]
      simp [RealPath.word,unscale,QuaternionAlgebra.one_re,QuaternionAlgebra.one_imI,
        QuaternionAlgebra.one_imJ,QuaternionAlgebra.one_imK]
      <;> rfl
  mul := by
    intro x y
    apply pairQ_ext
    · simp only [transport_mul,q_pad,word,map_mul,Subgroup.coe_mul,D.integral_mul]
    · intro k
      simp only [transport_mul,q_real,RealPath.word,map_mul,unscale_mul]
  den := by
    intro j
    apply both_ext
    · rw [map_mul,map_add,map_one,quad_map]
      exact D.inverse_eq j
    · intro k
      rw [map_mul,map_add,map_one,quad_map]
      exact mul_inv_cancel₀ (quad_pos p _).ne'
  const := by
    intro j
    apply pairQ_ext
    · rw [q_pad,chart_map]
      simp only [word,ev_const]
      exact D.integral_mark j
    · intro k
      rw [q_real,chart_map]
      simp only [RealPath.word,ev_const,realTuple,unscale_mark]
      rfl
  fixed := by
    intro i
    refine ⟨a.w i,pairQ_ext ?_ ?_⟩
    · rw [q_pad,q_pad]
      simp only [word,ev_var]
      rw [a.fixed i]
    · intro k
      rw [q_real,q_real]
      simp only [RealPath.word,ev_var]
      exact congrArg (unscale p) (a.real.sol k i)

theorem limits (x : a.model.ringB) :
    Pointed.HasLimit (atReal p) atTop x.val := by
  apply Pointed.limit_adjoin (atReal p) _ x.2
  rintro z ((⟨j,rfl⟩ | ⟨j,rfl⟩) | h)
  · exact ⟨_,tendsto_pi_nhds.mp a.real.t_limit j⟩
  · exact ⟨_,a.real.b_limit j⟩
  obtain ⟨w,_,hw⟩ := Set.mem_iUnion₂.mp h
  have c := (continuous_subtype_val.tendsto _).comp (a.real.word_limit w)
  rcases hw with rfl|rfl|rfl|rfl
  · exact ⟨_,(Quaternion.continuous_re.tendsto _).comp c⟩
  · exact ⟨_,(Quaternion.continuous_imI.tendsto _).comp c⟩
  · exact ⟨_,((Quaternion.continuous_imJ.tendsto _).comp c).div_const (scale p)⟩
  · exact ⟨_,((Quaternion.continuous_imK.tendsto _).comp c).div_const (scale p)⟩

end Realization
end Data
end Chief741
