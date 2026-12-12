import Chief741.Coordinates
import Mathlib.Data.Finsupp.Encodable

noncomputable section
namespace Chief741

theorem countable_field_adjoin (K : Type*) [Field K] [Countable K]
    {L : Type*} [Field L] [Algebra K L] {s : Set L} (hs : s.Countable) :
    Countable (IntermediateField.adjoin K s) := by
  haveI := hs.to_subtype
  let A := Algebra.adjoin K s
  haveI : Countable A := by
    haveI : Countable (MvPolynomial s K) := by
      change Countable ((s →₀ ℕ) →₀ K)
      infer_instance
    have e : s = Set.range (Subtype.val : s → L) := Subtype.range_coe.symm
    unfold A
    rw [e,Algebra.adjoin_range_eq_range_aeval]
    exact (Set.countable_range _).to_subtype
  have sub : (IntermediateField.adjoin K s : Set L) ⊆
      Set.range (fun x : A × A => x.1.val / x.2.val) := by
    intro x hx
    obtain ⟨a,ha,b,hb,h⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
    exact ⟨(⟨a,ha⟩,⟨b,hb⟩),h.symm⟩
  exact ((Set.countable_range _).mono sub).to_subtype

theorem Data.countable_E {p n r : ℕ} [Fact p.Prime] (D : Data p n r) (hn : 1 ≤ n) :
    Countable D.fieldE := by
  haveI : Countable D.group := countable_serial_hull hn D.marks
  haveI : Countable D.base := countable_field_adjoin ℚ (Set.countable_range D.zstar)
  apply countable_field_adjoin
  let coords (g : D.group) : Set ℚ_[p] := {(D.coord g).re,(D.coord g).imI,(D.coord g).imJ,(D.coord g).imK}
  have hc (g) : (coords g).Countable :=
    (((Set.countable_singleton _).insert _).insert _).insert _
  apply (Set.countable_iUnion hc).mono
  rintro x ⟨g,h⟩
  exact Set.mem_iUnion.mpr ⟨g,h⟩

end Chief741
