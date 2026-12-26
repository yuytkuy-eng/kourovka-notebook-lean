import Chief741.Transfer
import Chief741.Split

noncomputable section
namespace Chief741
open Matrix
set_option synthInstance.maxHeartbeats 100000

/-- Every chief factor is abelian. -/
def SI (G : Type*) [Group G] : Prop :=
  ∀ A B : Subgroup G, ∀ h : Chief A B,
    letI := h.lower_normal
    ∀ x y : A ⧸ B.subgroupOf A, x*y = y*x

/-- Every absolutely simple quotient of a serial subgroup is abelian. -/
def SN (G : Type*) [Group G] : Prop :=
  ∀ U : Subgroup G, Serial U → ∀ M : Subgroup U, ∀ _ : M.Normal,
    AbsolutelySimple (U ⧸ M) → ∀ x y : U ⧸ M, x*y = y*x

variable {p n : ℕ} [Fact p.Prime]

theorem si (hn : 1 ≤ n) : SI (P p n) := by
  intro A B h
  letI := h.lower_normal
  haveI : IsCyclic (A ⧸ B.subgroupOf A) := isCyclic_of_prime_card (theoremA_i hn h)
  exact IsCyclic.commutative.comm

theorem not_sn_of_Aiii (h : TheoremAiii p n) : ¬ SN (P p n) := by
  obtain ⟨U,s,_,M,m,_,_,⟨x,y,ne⟩,simple⟩ := h
  exact fun ab => ne (ab U s M m simple x y)

/-- A faithful two-dimensional representation over the field ℚₚ. -/
theorem linear (p n : ℕ) [Fact p.Prime] :
    ∃ f : P p n →* ((Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p])), Function.Injective f := by
  let g : P p n →* SpecialLinearGroup (Fin 2) ℚ_[p] :=
    (SpecialLinearGroup.map PadicInt.Coe.ringHom).comp (P p n).subtype
  refine ⟨SpecialLinearGroup.toLin'.comp g,SpecialLinearGroup.toLin'_injective.comp ?_⟩
  intro x y e
  exact Subtype.ext (liftMat_inj p (congrArg Subtype.val e))

end Chief741
