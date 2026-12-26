import Chief741.Local
import Chief741.Cyclic

/-! Unconditional statements of Theorems A and B. -/
noncomputable section
namespace Chief741
open Subgroup
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

variable {p n r : ℕ} [Fact p.Prime]

namespace Data
variable (D : Data p n r)

/-- Section 4. The generators of a finite piece satisfy a finite common system.
The realizations in the two components of the ring give the required specialization. -/
theorem localBranch : D.LocalBranch := by
  classical
  intro F hf
  have fg := (Group.fg_iff_subgroup_fg F).mpr hf.fg
  obtain ⟨s,hs,fs⟩ := Group.fg_iff.mp fg
  letI := fs.fintype
  let y := (Subtype.val : s → F)
  have c : closure (Set.range y) = ⊤ := by rwa [show Set.range y = s from Subtype.range_coe]
  have m : (laws s (Fin r)).map (ev y hf.inside) = ⊤ := by
    rw [laws_map,c,sup_top_eq,hf.internal_gen]
  have ex (i : s) : ∃ w : laws s (Fin r), y i = ev y hf.inside w := by
    obtain ⟨w,h,e⟩ := (show y i ∈ (laws s (Fin r)).map (ev y hf.inside) by
      rw [m]; exact mem_top _)
    exact ⟨⟨w,h⟩,e.symm⟩
  choose w e using ex
  have surj : Function.Surjective (ev y hf.inside) := by
    intro x
    obtain ⟨u,_,hu⟩ := (show x ∈ (laws s (Fin r)).map (ev y hf.inside) by
      rw [m]; exact mem_top _)
    exact ⟨u,hu⟩
  obtain ⟨real⟩ := RealPath.exists_path p w
  let a : Realization D F s := ⟨hf,y,w,e,surj,real⟩
  exact a.branch

/-- Corollary 5.1 for each finite piece, including the parity assertion. -/
theorem finite_odd (F : Subgroup D.group) (hf : D.family F) :
    FiniteDimensional D.base (D.partField F) ∧ Odd (Module.finrank D.base (D.partField F)) :=
  ⟨(D.localBranch F hf).1,D.odd_piece D.localBranch F hf⟩

theorem oddCoordinates : D.OddCoordinates := D.odd_of_branch D.localBranch

end Data

/-- Theorem B, allowing also the empty tuple. -/
theorem theoremB (p : ℕ) [Fact p.Prime] (r : ℕ) (hn : 1 ≤ n) : TheoremB p n r :=
  B_of_branch hn Data.localBranch

/-- Theorem A(iii). -/
theorem theoremA_iii (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) : TheoremAiii p n :=
  Aiii_of_B hn (theoremB p 2 hn)

/-- The three conclusions of Theorem A for every prime, including 2. -/
theorem theoremA (p : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
    (∀ A B : Subgroup (P p n), Chief A B → Nat.card (A ⧸ B.subgroupOf A) = p) ∧
    (∀ B : Subgroup (P p n), Serial B → ∀ (Q : Type) [Group Q] [Finite Q],
      ∀ f : B →* Q, Function.Surjective f → Group.IsNilpotent Q) ∧
    TheoremAiii p n :=
  A_of_B hn (theoremB p 2 hn)

end Chief741
