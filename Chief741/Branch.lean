import Chief741.PieceFields
import Chief741.Pieces

noncomputable section
namespace Chief741
open Filter
open scoped Topology Quaternion
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
variable {p n r : ℕ} [Fact p.Prime]

theorem realTuple_limit (p r : ℕ) [Fact p.Prime] :
    Tendsto (realTuple p (I := Fin r)) (𝓝 0) (𝓝 1) := by
  have c : Continuous (realTuple p (I := Fin r)) := continuous_pi fun i =>
    (realMark_continuous p).comp (continuous_pi fun j => continuous_apply (i,j))
  have e : realTuple p (0 : Fin r × Fin 3 → ℝ) = 1 := by
    funext i
    apply Subtype.ext
    change hamilton (cayley p (0 : Fin 3 → ℝ)) = 1
    ext <;> simp [hamilton,cayley,chart,quad]
  simpa only [e] using c.tendsto 0

namespace Data
variable (D : Data p n r)
abbrev family (F : Subgroup D.group) := Piece (Chief741.marks D.marks) F

/-- The local inputs from Lemmas 4.1 and 4.2. Finite-dimensionality and
real specialization arbitrarily close to 0 are both about the specific
p-adic coordinate field, not about a free choice of solutions in SU(2). -/
def LocalBranch : Prop :=
  ∀ F : Subgroup D.group, D.family F →
    FiniteDimensional D.base (D.partField F) ∧
    ∀ U ∈ 𝓝 (0 : Fin r × Fin 3 → ℝ), ∃ σ : D.partField F →+* ℝ,
      (fun i => σ (algebraMap D.base (D.partField F) (D.param i))) ∈ U

/-- Proposition 4.3, applied to the coordinate field of a finite piece. -/
theorem odd_piece (h : D.LocalBranch) (F : Subgroup D.group) (hf : D.family F) :
    Odd (Module.finrank D.base (D.partField F)) := by
  obtain ⟨fd,specialize⟩ := h F hf
  have ev := (realTuple_limit p r).eventually hf.unique
  obtain ⟨σ,u⟩ := specialize _ ev
  letI : Algebra D.base ℝ := (σ.comp (algebraMap D.base (D.partField F))).toAlgebra
  let g : D.partField F →ₐ[D.base] ℝ := { toRingHom := σ, commutes' := fun _ => rfl }
  let v := fun i => algebraMap D.base ℝ (D.param i)
  have same (f : D.partField F →ₐ[D.base] ℝ) :
      D.partRep F f ∘ hf.inside = realTuple p v :=
    funext fun i => D.partRep_eval F f i (hf.inside i) rfl
  apply odd_of_unique_real D.base (D.partField F)
  refine ⟨g,trivial,fun f _ => D.partRep_injective F ?_⟩
  exact u _ _ (same f) (same g)

theorem cover_one (x : D.fieldE) :
    ∃ F : Subgroup D.group, D.family F ∧ x ∈ D.partField F := by
  obtain ⟨x,hx⟩ := x
  change x ∈ IntermediateField.adjoin D.base D.values at hx
  induction hx using IntermediateField.adjoin_induction with
  | mem t ht =>
    obtain ⟨g,k⟩ := ht
    obtain ⟨F,hf,mg⟩ := Piece.cover (marks_generate D.marks) g
    refine ⟨F,hf,IntermediateField.subset_adjoin _ _ ⟨⟨g,mg⟩,?_⟩⟩
    rcases k with e|e|e|e
    · exact .inl (Subtype.ext e)
    · exact .inr (.inl (Subtype.ext e))
    · exact .inr (.inr (.inl (Subtype.ext e)))
    · exact .inr (.inr (.inr (Subtype.ext e)))
  | algebraMap a =>
    obtain ⟨F,hf,_⟩ := Piece.cover (marks_generate D.marks) 1
    exact ⟨F,hf,(D.partField F).algebraMap_mem a⟩
  | inv _ _ ih =>
    obtain ⟨F,hf,m⟩ := ih
    exact ⟨F,hf,(D.partField F).inv_mem m⟩
  | add _ _ _ _ ih ij =>
    obtain ⟨F,hf,m⟩ := ih
    obtain ⟨L,hl,k⟩ := ij
    exact ⟨F ⊔ L,hf.sup hl,(D.partField (F ⊔ L)).add_mem (D.part_mono le_sup_left m)
      (D.part_mono le_sup_right k)⟩
  | mul _ _ _ _ ih ij =>
    obtain ⟨F,hf,m⟩ := ih
    obtain ⟨L,hl,k⟩ := ij
    exact ⟨F ⊔ L,hf.sup hl,(D.partField (F ⊔ L)).mul_mem (D.part_mono le_sup_left m)
      (D.part_mono le_sup_right k)⟩

theorem cover_finite (s : Finset D.fieldE) :
    ∃ F : Subgroup D.group, D.family F ∧ ∀ x ∈ s, x ∈ D.partField F := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨F,hf,_⟩ := D.cover_one 0
    exact ⟨_,hf,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨F,hf,m⟩ := D.cover_one x
    obtain ⟨L,hl,k⟩ := ih
    refine ⟨F ⊔ L,hf.sup hl,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl|a
    · exact D.part_mono le_sup_left m
    · exact D.part_mono le_sup_right (k y a)

/-- Corollary 5.1. -/
theorem odd_of_branch (h : D.LocalBranch) : D.OddCoordinates := by
  intro s
  obtain ⟨F,hf,sub⟩ := D.cover_finite s
  exact ⟨D.partField F,sub,(h F hf).1,D.odd_piece h F hf⟩

end Data

theorem B_of_branch (hn : 1 ≤ n) (h : ∀ d : Data p n r, d.LocalBranch) :
    TheoremB p n r := B_of_corollary51 hn fun d => d.odd_of_branch (h d)

theorem Aiii_of_branch (hn : 1 ≤ n) (h : ∀ d : Data p n 2, d.LocalBranch) :
    TheoremAiii p n := Aiii_of_B hn (B_of_branch hn h)

end Chief741
