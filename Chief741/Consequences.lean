import Chief741.Coordinates
import Chief741.Real

/-! From the odd-degree assertion of Corollary 5.1 to both main theorems. -/
noncomputable section
namespace Chief741
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000
variable {p n r : ℕ} [Fact p.Prime]

namespace Data
variable (D : Data p n r)

def representation (σ : D.fieldE →+* ℝ) : D.group →* SU2 :=
  MonoidHom.mk' (fun x => asUnit (transport σ (D.rationalCoord x)) (by
    rw [map_norm,rational_norm,map_one])) (by
      intro x y
      apply Subtype.ext
      change hamilton (transport σ (D.rationalCoord (x*y))) =
        hamilton (transport σ (D.rationalCoord x)) * hamilton (transport σ (D.rationalCoord y))
      rw [rational_mul,transport_mul,hamilton_mul])

theorem representation_injective (σ : D.fieldE →+* ℝ) :
    Function.Injective (D.representation σ) := by
  intro x y e
  have a : hamilton (transport σ (D.rationalCoord x)) =
      hamilton (transport σ (D.rationalCoord y)) := congrArg Subtype.val e
  have b := transport_inj σ.injective (hamilton_inj a)
  exact D.coord_inj (congrArg (transport D.incl) b)

theorem representation_eval {σ : D.fieldE →+* ℝ} {u : Fin r × Fin 3 → ℝ}
    (e : ∀ i, σ (algebraMap D.base D.fieldE (D.param i)) = u i) :
    D.representation σ ∘ Chief741.marks D.marks = realTuple p u := by
  funext i
  apply Subtype.ext
  change hamilton (transport σ (D.rationalCoord (Chief741.marks D.marks i))) =
    hamilton (cayley p (fun j => u (i,j)))
  rw [rational_mark,cayley_map]
  simp only [Function.comp_def,e]

theorem dense_of_odd (h : D.OddCoordinates) : DenseInjections (Chief741.marks D.marks) SU2 := by
  refine (dense_realTuple p (Fin r)).mono ?_
  rintro _ ⟨u,gu,rfl⟩
  obtain ⟨σ,e⟩ := D.specialize h gu
  exact ⟨D.representation σ,D.representation_injective _,D.representation_eval e⟩

theorem B_of_odd (hn : 1 ≤ n) (h : D.OddCoordinates) : TheoremB p n r :=
  B_of_dense hn (D.dense_of_odd h)

theorem Aiii_of_odd (hn : 1 ≤ n) (d : Data p n 2) (h : d.OddCoordinates) :
    TheoremAiii p n := Aiii_of_B hn (d.B_of_odd hn h)

end Data

theorem B_of_corollary51 (hn : 1 ≤ n) (h : ∀ d : Data p n r, d.OddCoordinates) :
    TheoremB p n r := by
  obtain ⟨d⟩ := data_exists p r hn
  exact d.B_of_odd hn (h d)

end Chief741
