import Chief741.Split
import Chief741.Transfer
import Chief741.Generic
import Chief741.Odd

noncomputable section
namespace Chief741
open Matrix
set_option maxHeartbeats 800000

/-- The data of §3. No condition on number fields or real embeddings is included. -/
structure Data (p n r : ℕ) [Fact p.Prime] where
  alpha : ℤ_[p]
  unit : IsUnit alpha
  split : alpha^2 = -disc p ℤ_[p]
  z : Fin r × Fin 3 → ℤ_[p]
  small : ∀ i, (p : ℤ_[p])^(max 2 n) ∣ z i
  generic : AlgebraicIndependent ℚ (fun i => (z i : ℚ_[p]))
  marks : Fin r → P p n
  deep : ∀ i, (marks i).val ∈ P p (max 2 n)
  marked : ∀ i, liftMat (marks i) =
    rho (alpha : ℚ_[p]) (cayley p (fun j => (z (i,j) : ℚ_[p])))

variable {p n r : ℕ} [Fact p.Prime]

theorem data_exists (p r : ℕ) [Fact p.Prime] (hn : 1 ≤ n) : Nonempty (Data p n r) := by
  obtain ⟨a,ua,ha⟩ := splitting_unit p
  obtain ⟨z,hz,g⟩ := generic_padic p (max 2 n) (Fin r × Fin 3)
  choose m hm he using fun i : Fin r => make_mark ha hn (le_max_right 2 n)
    (v := fun j => z (i,j)) (fun j => hz (i,j))
  exact ⟨⟨a,ua,ha,z,hz,g,m,hm,he⟩⟩

namespace Data
variable (D : Data p n r)

abbrev group := T D.marks
abbrev zstar (i : Fin r × Fin 3) := (D.z i : ℚ_[p])
abbrev base := IntermediateField.adjoin ℚ (Set.range D.zstar)

theorem alpha_ne : (D.alpha : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr D.unit.ne_zero

/-- The inclusion (3.4) at the matrix level. -/
theorem group_deep (x : D.group) : x.val.val ∈ P p (max 2 n) := by
  let U := ((red p (max 2 n)).comp (P p n).subtype).ker
  have le : Subgroup.closure (Set.range D.marks) ≤ U := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact D.deep i
  exact (hull_le le local_normal) x.property

def coord (x : D.group) : H p ℚ_[p] :=
  decode p (D.alpha : ℚ_[p]) (liftMat x.val)

theorem coord_inj : Function.Injective D.coord := by
  intro x y e
  have a := congrArg (rho (D.alpha : ℚ_[p])) e
  simp only [coord,rho_decode D.alpha_ne] at a
  exact Subtype.ext (Subtype.ext (liftMat_inj p a))

theorem coord_mul (x y : D.group) : D.coord (x*y) = D.coord x * D.coord y := by
  apply (splitEquiv D.alpha_ne (split_coeff D.split)).injective
  change rho _ (D.coord (x*y)) = rho _ (D.coord x * D.coord y)
  rw [rho_mul (split_coeff D.split)]
  simp only [coord,rho_decode D.alpha_ne]
  exact liftMat_mul _ _

theorem coord_norm (x : D.group) : normForm (D.coord x) = 1 := by
  rw [← rho_det (split_coeff D.split),coord,rho_decode D.alpha_ne,liftMat_det]

theorem coord_mark (i : Fin r) :
    D.coord (Chief741.marks D.marks i) = cayley p (fun j => D.zstar (i,j)) := by
  change decode p (D.alpha : ℚ_[p]) (liftMat (p := p) (D.marks i).val) = _
  rw [D.marked,decode_rho D.alpha_ne]

/-- The actual coordinate field E from Corollary 5.1. -/
def values : Set ℚ_[p] := {t | ∃ x : D.group,
    t = (D.coord x).re ∨ t = (D.coord x).imI ∨ t = (D.coord x).imJ ∨ t = (D.coord x).imK}

abbrev fieldE := IntermediateField.adjoin D.base D.values

def incl : D.fieldE →+* ℚ_[p] := D.fieldE.val.toRingHom

def rationalCoord (x : D.group) : H p D.fieldE :=
  ⟨⟨(D.coord x).re,IntermediateField.subset_adjoin _ _ ⟨x,.inl rfl⟩⟩,
   ⟨(D.coord x).imI,IntermediateField.subset_adjoin _ _ ⟨x,.inr (.inl rfl)⟩⟩,
   ⟨(D.coord x).imJ,IntermediateField.subset_adjoin _ _ ⟨x,.inr (.inr (.inl rfl))⟩⟩,
   ⟨(D.coord x).imK,IntermediateField.subset_adjoin _ _ ⟨x,.inr (.inr (.inr rfl))⟩⟩⟩

theorem incl_coord (x : D.group) : transport D.incl (D.rationalCoord x) = D.coord x := rfl

theorem rational_mul (x y : D.group) :
    D.rationalCoord (x*y) = D.rationalCoord x * D.rationalCoord y := by
  apply transport_inj D.incl.injective
  rw [transport_mul,incl_coord,incl_coord,incl_coord,coord_mul]

theorem rational_norm (x : D.group) : normForm (D.rationalCoord x) = 1 := by
  apply D.incl.injective
  rw [← map_norm,incl_coord,coord_norm,map_one]

def param (i : Fin r × Fin 3) : D.base :=
  ⟨D.zstar i,IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩

theorem rational_mark (i : Fin r) : D.rationalCoord (Chief741.marks D.marks i) =
    cayley p (fun j => algebraMap D.base D.fieldE (D.param (i,j))) := by
  apply transport_inj D.incl.injective
  rw [incl_coord,coord_mark,cayley_map]
  rfl

/-- A concrete statement of the algebraic input still needed from §4. -/
def OddCoordinates := LocallyOdd D.base D.fieldE

theorem specialize (odd : D.OddCoordinates) {u : Fin r × Fin 3 → ℝ}
    (gu : AlgebraicIndependent ℚ u) :
    ∃ f : D.fieldE →+* ℝ, ∀ i, f (algebraMap D.base D.fieldE (D.param i)) = u i := by
  obtain ⟨σ,hσ⟩ := base_embedding D.generic gu
  letI : Algebra D.base ℝ := σ.toAlgebra
  obtain ⟨f⟩ := LocallyOdd.extend D.base D.fieldE odd
  exact ⟨f.toRingHom,fun i => (f.commutes (D.param i)).trans (hσ i)⟩

end Data
end Chief741
