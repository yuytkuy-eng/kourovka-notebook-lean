import Chief741.Pair
import Chief741.Chief

noncomputable section
namespace Chief741
open Subgroup
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {G S I : Type*} [Group G] [Group S]

def DenseInjections (a : I → G) (S : Type*) [Group S]
    [TopologicalSpace S] : Prop :=
  Dense {b : I → S | ∃ f : G →* S, Function.Injective f ∧ f ∘ a = b}

/-- Last compactness step in §5, for arbitrary compact Hausdorff targets. -/
theorem onto_of_dense [TopologicalSpace S] [T2Space S] [CompactSpace S] [ContinuousMul S]
    {a : I → G} (h : DenseInjections a S) :
    Function.Surjective (fun f : G →* S => f ∘ a) := by
  let C := {f : G → S | ∀ x y, f (x*y) = f x * f y}
  have cl : IsClosed C := by
    unfold C
    simp only [Set.setOf_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => ?_
    exact isClosed_eq (continuous_apply _) ((continuous_apply x).mul (continuous_apply y))
  let e : (G → S) → I → S := fun f => f ∘ a
  have ce : Continuous e := continuous_pi fun i => continuous_apply (a i)
  have den : Dense (e '' C) := by
    apply Dense.mono _ h
    rintro _ ⟨f,_,rfl⟩
    exact ⟨f,fun x y => map_mul f x y,rfl⟩
  intro b
  have hb := den b
  rw [(cl.isCompact.image ce).isClosed.closure_eq] at hb
  obtain ⟨f,hf,ef⟩ := hb
  exact ⟨MonoidHom.mk' f hf,ef⟩

abbrev T (a : I → G) := hull (closure (Set.range a))

def marks (a : I → G) : I → T a :=
  fun i => ⟨a i,le_hull (B := closure (Set.range a)) (subset_closure (Set.mem_range_self i))⟩

theorem marks_generate (a : I → G) :
    hull (closure (Set.range (marks a))) = ⊤ := by
  have e : closure (Set.range (marks a)) = (closure (Set.range a)).subgroupOf (T a) := by
    apply map_injective (T a).subtype_injective
    rw [MonoidHom.map_closure,← Set.range_comp,map_subgroupOf_eq_of_le le_hull]
    rfl
  rw [e]
  exact hull_inside _

/-- Theorem B, stated in the unit quaternion model. -/
def TheoremB (p n r : ℕ) [Fact p.Prime] : Prop :=
  ∃ a : Fin r → P p n, Serial (T a) ∧ Countable (T a) ∧
    Function.Surjective (fun f : T a →* SU2 => f ∘ marks a) ∧ DenseInjections (marks a) SU2

variable {p n r : ℕ} [Fact p.Prime]

theorem B_of_dense (hn : 1 ≤ n) {a : Fin r → P p n} (h : DenseInjections (marks a) SU2) :
    TheoremB p n r :=
  ⟨a,serial_hull _,countable_serial_hull hn a,onto_of_dense h,h⟩

def TheoremAiii (p n : ℕ) [Fact p.Prime] : Prop :=
  ∃ U : Subgroup (P p n), Serial U ∧ Countable U ∧
    ∃ M : Subgroup U, ∃ _ : M.Normal,
      Countable (U ⧸ M) ∧ Infinite (U ⧸ M) ∧
      (∃ x y : U ⧸ M, x*y ≠ y*x) ∧ AbsolutelySimple (U ⧸ M)

/-- Theorem A(iii) needs only the evaluation assertion for two generators. -/
theorem Aiii_of_onto (hn : 1 ≤ n) {a : Fin 2 → P p n}
    (onto : Function.Surjective (fun f : T a →* SU2 => f ∘ marks a)) : TheoremAiii p n := by
  obtain ⟨x,y,nx,rel⟩ := perfect_pair
  let target := ![x,y]
  obtain ⟨f,hf⟩ := onto target
  let D := closure (Set.range (marks a))
  have im : D.map f = Subgroup.closure ({x,y} : Set SU2) := by
    unfold D
    rw [MonoidHom.map_closure,← Set.range_comp,show f ∘ marks a = target from hf]
    apply congrArg Subgroup.closure
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [target]
    · rintro (rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have ne : D.map f ≠ ⊥ := by
    intro e
    have hx : x ∈ D.map f := by rw [im]; exact subset_closure (by simp)
    exact nx (mem_bot.mp (e ▸ hx))
  have pf : D.map f ≤ ⁅D.map f,D.map f⁆ := by rw [im]; exact pair_perfect rel
  obtain ⟨M,mn,ab,perf⟩ := simple_quotient (fg_range (marks a)) (marks_generate a) f ne pf
  letI := ab.1
  haveI ct : Countable (T a) := countable_serial_hull hn a
  have ser : Serial (T a) := serial_hull _
  refine ⟨T a,ser,ct,M,mn,(QuotientGroup.mk'_surjective M).countable,?_,nonabelian_perfect perf,ab⟩
  apply not_finite_iff_infinite.mp
  intro fin
  haveI nil := theoremA_ii hn ser (QuotientGroup.mk' M) (QuotientGroup.mk'_surjective M)
  exact (IsSolvable.commutator_lt_top_of_nontrivial (T a ⧸ M)).ne perf

theorem Aiii_of_B (hn : 1 ≤ n) (h : TheoremB p n 2) : TheoremAiii p n := by
  obtain ⟨_,_,_,onto,_⟩ := h
  exact Aiii_of_onto hn onto

/-- All three conclusions, with the dependency on Theorem B explicit. -/
theorem A_of_B (hn : 1 ≤ n) (h : TheoremB p n 2) :
    (∀ A B : Subgroup (P p n), Chief A B → Nat.card (A ⧸ B.subgroupOf A) = p) ∧
    (∀ B : Subgroup (P p n), Serial B → ∀ (Q : Type) [Group Q] [Finite Q],
      ∀ f : B →* Q, Function.Surjective f → Group.IsNilpotent Q) ∧
    TheoremAiii p n :=
  ⟨fun _ _ => theoremA_i hn, fun _ s _ _ _ f => theoremA_ii hn s f, Aiii_of_B hn h⟩

end Chief741
