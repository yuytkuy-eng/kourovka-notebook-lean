import Chief741.Finite
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Topology.Instances.Matrix

/-! The actual congruence subgroups of SL₂(ℤ_[p]), including p = 2. -/
noncomputable section
namespace Chief741
open Matrix
open scoped MatrixGroups
variable (p : ℕ) [Fact p.Prime]

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ_[p]
abbrev SL2 := SL(2, ℤ_[p])
abbrev res (k : ℕ) : ℤ_[p] →+* ZMod (p ^ k) := PadicInt.toZModPow k
def red (k : ℕ) : SL2 p →* SL(2, ZMod (p ^ k)) :=
  SpecialLinearGroup.map (res p k)

def P (n : ℕ) : Subgroup (SL2 p) := (red p n).ker

variable {p} {i j k n : ℕ}

theorem res_iff {x y : ℤ_[p]} : res p k x = res p k y ↔ (p : ℤ_[p]) ^ k ∣ x - y := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker, res,PadicInt.ker_toZModPow,
    Ideal.mem_span_singleton]

theorem red_iff {x y : SL2 p} :
    red p k x = red p k y ↔ ∀ i j, res p k (x i j) = res p k (y i j) :=
  SpecialLinearGroup.ext_iff _ _

theorem mem_P {x : SL2 p} :
    x ∈ P p k ↔ ∀ i j, (p : ℤ_[p]) ^ k ∣ x i j - (1 : Mat p) i j := by
  rw [P,MonoidHom.mem_ker,← map_one (red p k),red_iff]
  exact forall_congr' fun _ => forall_congr' fun _ => res_iff

theorem red_down {x y : SL2 p} (le : i ≤ j) (e : red p j x = red p j y) :
    red p i x = red p i y :=
  red_iff.mpr fun a b => res_iff.mpr ((pow_dvd_pow _ le).trans
    (res_iff.mp (red_iff.mp e a b)))

theorem P_down (le : i ≤ j) : P p j ≤ P p i :=
  fun _ hx => mem_P.mpr fun a b => (pow_dvd_pow _ le).trans (mem_P.mp hx a b)

theorem red_sep {x y : SL2 p} (h : ∀ k, red p (n+k) x = red p (n+k) y) : x = y := by
  apply SpecialLinearGroup.ext
  intro a b
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  exact red_iff.mp (red_down (Nat.le_add_left k n) (h k)) a b

theorem prod_zero {x y : SL2 p} (hx : x ∈ P p i) (hy : y ∈ P p j) :
    (res p (i+j)).mapMatrix ((x.val - 1) * (y.val - 1)) = 0 := by
  ext a b
  change res p (i+j) _ = 0
  rw [← RingHom.mem_ker, res,PadicInt.ker_toZModPow,Ideal.mem_span_singleton, pow_add,
    Matrix.mul_apply]
  exact Finset.dvd_sum fun c _ => mul_dvd_mul (mem_P.mp hx a c) (mem_P.mp hy c b)

/-- Equation (2.2), in its equivalent form modulo p^(i+j). -/
theorem commute_red {x y : SL2 p} (hx : x ∈ P p i) (hy : y ∈ P p j) :
    Commute (red p (i+j) x) (red p (i+j) y) := by
  have a := prod_zero hx hy
  have b := prod_zero hy hx
  rw [Nat.add_comm j i] at b
  have h := a.trans b.symm
  simp only [map_mul,map_sub,map_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one] at h
  change _ * _ = _ * _
  apply Subtype.ext
  change (res p (i+j)).mapMatrix x.val * (res p (i+j)).mapMatrix y.val =
    (res p (i+j)).mapMatrix y.val * (res p (i+j)).mapMatrix x.val
  exact sub_eq_zero.mp (by
    rw [← sub_eq_zero] at h
    convert h using 1
    abel)

/-- Agreement of conjugators improves by one level. -/
theorem red_step {x y b : SL2 p} (hb : b ∈ P p 1) (h : red p k x = red p k y) :
    red p (k+1) (x*b*x⁻¹) = red p (k+1) (y*b*y⁻¹) := by
  have c := (commute_red (show y⁻¹*x ∈ P p k from (red p k).eq_iff.mp h) hb).eq
  rw [map_mul,map_inv] at c
  simp only [map_mul,map_inv]
  calc
    _ = red p (k+1) y * ((red p (k+1) y)⁻¹ * red p (k+1) x * red p (k+1) b) *
        (red p (k+1) x)⁻¹ := by group
    _ = _ := by rw [c]; group

private theorem closed_cong (k : ℕ) (x : SL2 p) :
    IsClosed {M : Mat p | M.det = 1 ∧ ∀ a b, res p k (M a b) = res p k (x a b)} := by
  have hd : IsClosed {M : Mat p | M.det = 1} := isClosed_eq continuous_id.matrix_det continuous_const
  suffices h : IsClosed {M : Mat p | ∀ a b, res p k (M a b) = res p k (x a b)} from hd.inter h
  simp only [Set.setOf_forall, res_iff, ← Ideal.mem_span_singleton,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le ?_ continuous_const
  have h : Continuous (fun M : Mat p => M a b) :=
    continuous_id.matrix_elem a b
  exact (h.sub continuous_const).norm

theorem complete_P (z : ℕ → P p n)
    (h : ∀ k, red p (n+k) (z k) = red p (n+k) (z (k+1))) :
    ∃ x : P p n, ∀ k, red p (n+k) x = red p (n+k) (z k) := by
  letI : CompactSpace (Mat p) := inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[p]))
  let C := fun k => {M : Mat p | M.det = 1 ∧
    ∀ a b, res p (n+k) (M a b) = res p (n+k) ((z k).val a b)}
  have down (k) : C (k+1) ⊆ C k := by
    intro M hm
    have e : red p (n+(k+1)) ⟨M,hm.1⟩ = red p (n+(k+1)) (z (k+1)) := red_iff.mpr hm.2
    exact ⟨hm.1,red_iff.mp ((red_down (Nat.le_succ (n+k)) e).trans (h k).symm)⟩
  have ne (k) : (C k).Nonempty := ⟨(z k).val.val,(z k).val.property,fun _ _ => rfl⟩
  have cl (k) : IsClosed (C k) := closed_cong (p := p) (n+k) (z k).val
  obtain ⟨M,hM⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C down ne
    (cl 0).isCompact cl
  have m := Set.mem_iInter.mp hM
  let x : SL2 p := ⟨M,(m 0).1⟩
  have e (k) : red p (n+k) x = red p (n+k) (z k) := red_iff.mpr (m k).2
  exact ⟨⟨x,(e 0).trans (show red p n (z 0) = 1 from (z 0).2)⟩,e⟩

def padicTower (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) : Tower (P p n) where
  R k := SL(2, ZMod (p ^ (n+k)))
  red k := (red p (n+k)).comp (P p n).subtype
  start x y := (show red p n x = 1 from x.2).trans (show red p n y = 1 from y.2).symm
  down le := fun h => red_down (Nat.add_le_add_left le n) h
  sep h := Subtype.ext (red_sep h)
  step _ _ _ b h := red_step (P_down hn b.property) h
  complete := complete_P

/-- Theorem A(ii). No continuity is assumed of f or closedness of B. -/
theorem theoremA_ii (hn : 1 ≤ n) {B : Subgroup (P p n)} (hb : Serial B)
    {S : Type*} [Group S] [Finite S] (f : B →* S) (hf : Function.Surjective f) :
    Group.IsNilpotent S := nilpotent_image (padicTower p n hn) hb f hf

theorem countable_serial_hull (hn : 1 ≤ n) {J : Type*} [Finite J] (a : J → P p n) :
    Countable (hull (Subgroup.closure (Set.range a))) :=
  countable_hull (padicTower p n hn) a

end Chief741
