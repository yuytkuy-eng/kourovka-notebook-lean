import MinimalRank.Diagonal

/-!
# The exact number of elements needed to preserve all minimizers
-/

namespace MinimalRank

open Subgroup

variable {H : Type*} [Group H] {F K N : Subgroup H} {r : ℕ} {s : Finset H}

/-- The finite set preserves both the minimum rank and all minimizing overgroups. -/
structure Witness (F : Subgroup H) (r : ℕ) (s : Finset H) : Prop where
  inside : gen s ≤ F
  minimum : IsMinRank (gen s) r
  same : crit (gen s) r = crit F r

/-- A witness of size k exists and every witness has at least k elements. -/
def OptimalSize (F : Subgroup H) (r k : ℕ) : Prop :=
  (∃ s : Finset H, Witness F r s ∧ s.card = k) ∧
  ∀ t : Finset H, Witness F r t → k ≤ t.card

/-- With at most r generators a witness would itself generate a minimizer. -/
theorem short_witness (hw : Witness F r s) (hc : s.card ≤ r) : gen s = F := by
  have h : gen s ∈ crit (gen s) r := ⟨le_rfl, s, hc, rfl⟩
  rw [hw.same] at h
  exact le_antisymm hw.inside h.1

theorem lower_bound (hF : ¬AtMost F r) (hw : Witness F r s) : r + 1 ≤ s.card := by
  apply Nat.succ_le_of_lt
  exact Nat.lt_of_not_ge (fun he => hF ⟨s, he, short_witness hw he⟩)

theorem exact_small (h : IsMinRank F r) (hF : AtMost F r) : OptimalSize F r r := by
  obtain ⟨s, hs, he⟩ := hF
  refine ⟨⟨s, ?_, le_antisymm hs (h.lower he.ge (gen_bound s))⟩, ?_⟩
  · rw [← he] at h ⊢
    exact ⟨le_rfl, h, rfl⟩
  · exact fun t ht => ht.minimum.lower le_rfl (gen_bound t)

/-- One element of F suffices to test containment of a noncyclic F within
the finite family of minimizers for any N, even when N has infinite rank. -/
theorem one_more [IsMulTorsionFree H] (T : FiniteResults H) (J : Diagonal H)
    (hF : ¬AtMost F 1) (hm : IsMinRank N r) :
    ∃ x ∈ F, ∀ K ∈ crit N r, x ∈ K → F ≤ K := by
  classical
  let B : Set (Subgroup H) := {K | K ∈ crit N r ∧ ¬F ≤ K}
  have fin : B.Finite := (restrict_family T hm).1.subset (fun _ h => h.1)
  have infi : ∀ K ∈ B, ¬(K.subgroupOf F).FiniteIndex := by
    intro K hK
    exact infinite_index T J hF (compressed hm hK.1) hK.1.2 hK.2
  obtain ⟨x, hx, ha⟩ := avoid fin infi
  refine ⟨x, hx, ?_⟩
  intro K hK hxK
  exact Classical.byContradiction fun hb => ha K ⟨hK, hb⟩ hxK

theorem exact_large [IsMulTorsionFree H] (T : FiniteResults H) (J : Diagonal H)
    (h : IsMinRank F r) (hF : ¬AtMost F r) : OptimalSize F r (r + 1) := by
  classical
  obtain ⟨s, hs, hc, hm⟩ := greedy T h r le_rfl
  obtain ⟨x, hx, good⟩ := one_more T J (noncyclic h hF) hm
  have hleft : gen s ≤ gen (insert x s) :=
    gen_le.mpr fun y hy => gen_mem (Finset.mem_insert_of_mem hy)
  have hright : gen (insert x s) ≤ F := by
    apply gen_le.mpr
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | he
    · exact hx
    · exact hs (gen_mem he)
  have hw : Witness F r (insert x s) := by
    refine ⟨hright, ?_, ?_⟩
    · obtain ⟨K, hk, hK⟩ := h.attained
      exact ⟨⟨K, hright.trans hk, hK⟩, fun sub b => hm.lower (hleft.trans sub) b⟩
    · ext K
      constructor
      · intro hK
        exact ⟨good K ⟨hleft.trans hK.1, hK.2⟩
          (hK.1 (gen_mem (Finset.mem_insert_self x s))), hK.2⟩
      · intro hK
        exact ⟨hright.trans hK.1, hK.2⟩
  have bound : (insert x s).card ≤ r + 1 :=
    (Finset.card_insert_le x s).trans (Nat.add_le_add_right hc.le 1)
  exact ⟨⟨_, hw, le_antisymm bound (lower_bound hF hw)⟩, fun _ => lower_bound hF⟩

/-- The optimal size is r if F attains the minimum, and r + 1 otherwise. -/
theorem sharp [IsMulTorsionFree H] (T : FiniteResults H) (J : Diagonal H)
    (h : IsMinRank F r) :
    (AtMost F r → OptimalSize F r r) ∧ (¬AtMost F r → OptimalSize F r (r + 1)) :=
  ⟨exact_small h, exact_large T J h⟩

end MinimalRank
