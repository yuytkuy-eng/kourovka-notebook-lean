import Equalizer.Cosets

/-!
# No proper overgroup of A in D has fewer than four generators

The proof works uniformly for every L with A ≤ L < D. The fourth independent
bit is read on t² if t² ∈ L, and on t² y t⁻² otherwise.
-/

namespace Equalizer

open FreeGroup (of)
open Subgroup

variable (L : Subgroup D)

private theorem t_out (hle : A ≤ L) (hne : L ≠ ⊤) : t ∉ L := by
  intro ht
  apply hne
  apply top_unique
  rw [← FreeGroup.closure_range_of (Fin 3)]
  apply (Subgroup.closure_le L).mpr
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact ht
  · exact hle (word_mem 0)
  · exact hle (word_mem 1)

private noncomputable def paint (c : Fin 4 → Bit) : Fin 3 → (D ⧸ L) → Bit := by
  classical
  exact fun i s =>
    if i = 0 then (if s = origin L then c 3 else 1)
    else if i = 1 then (if s = origin L then c 0 else c 2)
    else (if s = origin L then c 1 else c 3)

private theorem independent (hle : A ≤ L) (hne : L ≠ ⊤) :
    Function.Injective (fun c => read L (paint L c)) := by
  classical
  have ht := t_out L hle hne
  have hx : x ∈ L := hle (word_mem 0)
  have hy : y ∈ L := hle (word_mem 1)
  have hx' : conjWord t x ∈ L := hle (word_mem 2)
  have hy' : conjWord (t ^ 2) y ∈ L := hle (word_mem 3)
  have ht' : t⁻¹ ∉ L := fun h => ht (by simpa using L.inv_mem h)
  intro c d he
  change read L (paint L c) = read L (paint L d) at he
  funext i
  fin_cases i
  · have e := DFunLike.congr_fun he ⟨of 1,hx⟩
    rw [read_gen, read_gen] at e
    simpa [paint] using e
  · have e := DFunLike.congr_fun he ⟨of 2,hy⟩
    rw [read_gen, read_gen] at e
    simpa [paint] using e
  · have e := DFunLike.congr_fun he ⟨conjWord t (of 1),hx'⟩
    rw [read_conj, read_conj] at e
    simpa [paint, fix_iff, ht'] using e
  · by_cases h2 : t ^ 2 ∈ L
    · have e := DFunLike.congr_fun he ⟨t ^ 2,h2⟩
      rw [read_square, read_square] at e
      simpa [paint, fix_iff, ht] using e
    · have h2' : (t ^ 2)⁻¹ ∉ L := fun h => h2 (by simpa using L.inv_mem h)
      have e := DFunLike.congr_fun he ⟨conjWord (t ^ 2) (of 2),hy'⟩
      rw [read_conj, read_conj] at e
      simpa [paint, fix_iff, h2'] using e

theorem overgroup_bound [Group.FG L] (hle : A ≤ L) (hne : L ≠ ⊤) :
    4 ≤ Group.rank L :=
  rank_lower _ (independent L hle hne)

theorem rank_A : Group.rank A = 4 :=
  le_antisymm A_rank_le (overgroup_bound A le_rfl A_ne_top)

end Equalizer
