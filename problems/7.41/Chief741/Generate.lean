import Chief741.Integral
import Chief741.Compare

noncomputable section
namespace Chief741.Data
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
variable {p n r : ℕ} [Fact p.Prime] (D : Data p n r) (F : Subgroup D.group)

/-- The canonical inclusion of the coordinate field of a piece in the p-adics. -/
def partMap : D.partField F →+* ℚ_[p] := D.incl.comp (D.partField F).val.toRingHom

abbrev tau (j : Fin r × Fin 3) : D.partField F :=
  algebraMap D.base (D.partField F) (D.param j)

theorem partMap_tau (j) : D.partMap F (D.tau F j) = D.zstar j := rfl

theorem partMap_coord (x : F) :
    transport (D.partMap F) (D.partCoord F x) = D.coord x.val := rfl

theorem base_gen (S : Subfield (D.partField F)) (h : ∀ j, D.tau F j ∈ S)
    (x : D.base) : algebraMap D.base (D.partField F) x ∈ S := by
  let f := algebraMap D.base (D.partField F)
  obtain ⟨x,hx⟩ := x
  change x ∈ IntermediateField.adjoin ℚ (Set.range D.zstar) at hx
  change f ⟨x,hx⟩ ∈ S
  induction hx using IntermediateField.adjoin_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    exact h i
  | algebraMap a =>
    have e : f (algebraMap ℚ D.base a) ∈ S := by
      rw [eq_ratCast,map_ratCast]
      exact SubfieldClass.ratCast_mem _ _
    exact e
  | add x y hx hy a b =>
    change f (⟨x,hx⟩ + ⟨y,hy⟩) ∈ S
    rw [map_add]; exact S.add_mem a b
  | mul x y hx hy a b =>
    change f (⟨x,hx⟩ * ⟨y,hy⟩) ∈ S
    rw [map_mul]; exact S.mul_mem a b
  | inv x hx a =>
    change f (⟨x,hx⟩⁻¹) ∈ S
    rw [map_inv₀]; exact S.inv_mem a

theorem part_gen (S : Subfield (D.partField F)) (h : ∀ j, D.tau F j ∈ S)
    (k : ∀ x, components (D.partCoord F x) ⊆ S) (x : D.partField F) : x ∈ S := by
  obtain ⟨x,hx⟩ := x
  change x ∈ IntermediateField.adjoin D.base (D.partValues F) at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem t ht =>
    obtain ⟨x,rfl|rfl|rfl|rfl⟩ := ht
    · exact (components_sub.mp (k x)).1
    · exact (components_sub.mp (k x)).2.1
    · exact (components_sub.mp (k x)).2.2.1
    · exact (components_sub.mp (k x)).2.2.2
  | algebraMap a => exact D.base_gen F S h a
  | add _ _ _ _ a b => exact S.add_mem a b
  | mul _ _ _ _ a b => exact S.mul_mem a b
  | inv _ _ a => exact S.inv_mem a

end Chief741.Data
