import Equalizer.Embedding
import Equalizer.Overgroups
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# A counterexample to Bergman's Kourovka Notebook Problem 20.8

The ambient group is the free group on a,b. Both subgroups are actual
subgroups of this same ambient group. The bound on all proper overgroups
is also stated without a finite-generation hypothesis, using finite sets.
-/

namespace Equalizer

open Subgroup

def H : Subgroup F := g.range
def K : Subgroup F := A.map g

noncomputable def toH : D ≃* H := MonoidHom.ofInjective g_injective

theorem toH_val (w : D) : (toH w : F) = g w := rfl

instance fg_H : Group.FG H := Group.fg_of_surjective (f := toH.toMonoidHom) toH.surjective

noncomputable def toK : A ≃* K := A.equivMapOfInjective g g_injective

instance fg_K : Group.FG K := Group.fg_of_surjective (f := toK.toMonoidHom) toK.surjective

theorem rank_H : Group.rank H = 3 := (Group.rank_congr toH).symm.trans (free_rank 3)

theorem rank_K : Group.rank K = 4 := (Group.rank_congr toK).symm.trans rank_A

theorem K_lt_H : K < H := by
  constructor
  · rintro z ⟨w, _, rfl⟩
    exact ⟨w,rfl⟩
  · intro le
    have ht : g t ∈ H := ⟨t,rfl⟩
    obtain ⟨w,hw,he⟩ := le ht
    exact t_not_mem (g_injective he ▸ hw)

theorem H_lt_top : H < ⊤ := lt_top_iff_ne_top.mpr fun e =>
  b_not_mem (show b ∈ H from e.symm ▸ Subgroup.mem_top b)

noncomputable def phi : H →* F := h.comp toH.symm.toMonoidHom

theorem phi_injective : Function.Injective phi := h_injective.comp toH.symm.injective

theorem phi_apply (w : D) : phi (toH w) = h w := by simp [phi]

theorem phi_ne : phi ≠ H.subtype := by
  intro he
  have hx := phi_apply t
  rw [he, Subgroup.subtype_apply, toH_val, g_t, h_t] at hx
  exact a_ne_b hx

theorem phi_fixes (z : H) (hz : (z : F) ∈ K) : phi z = (z : F) := by
  obtain ⟨w,hw,he⟩ := hz
  have e : toH w = z := Subtype.ext he
  rw [← e, phi_apply, toH_val, agree hw]

/-- Pull any proper intermediate subgroup back along the first embedding. -/
theorem intermediate_rank (L : Subgroup F) [Group.FG L] (hK : K ≤ L) (hH : L < H) :
    4 ≤ Group.rank L := by
  have hle : A ≤ L.comap g := Subgroup.map_le_iff_le_comap.mp hK
  have eq : (L.comap g).map g = L := Subgroup.map_comap_eq_self hH.le
  have hne : L.comap g ≠ ⊤ := by
    intro e
    rw [e, ← MonoidHom.range_eq_map] at eq
    exact (ne_of_lt hH) eq.symm
  let iso : (L.comap g) ≃* L :=
    ((L.comap g).equivMapOfInjective g g_injective).trans (MulEquiv.subgroupCongr eq)
  haveI : Group.FG (L.comap g) :=
    Group.fg_of_surjective (f := iso.symm.toMonoidHom) iso.symm.surjective
  exact (overgroup_bound _ hle hne).trans (Group.rank_congr iso).le

/-- Every finite generating set for any such L has at least four elements. -/
theorem generator_bound (L : Subgroup F) (hK : K ≤ L) (hH : L < H)
    (s : Finset F) (hs : closure (s : Set F) = L) : 4 ≤ s.card := by
  subst L
  exact (intermediate_rank _ hK hH).trans (rank_closure_finset_le_card s)

/-- All the hypotheses of 20.8, with an injective homomorphism different
from inclusion fixing K pointwise. No theorem on equalizers is assumed. -/
theorem kourovka_20_8 :
    IsFreeGroup F ∧ IsFreeGroup H ∧ IsFreeGroup K ∧
    K < H ∧ H < ⊤ ∧
    Group.rank F = 2 ∧ Group.rank H = 3 ∧ Group.rank K = 4 ∧
    Group.rank H < Group.rank K ∧
    (∀ L : Subgroup F, K ≤ L → L < H →
      ∀ s : Finset F, closure (s : Set F) = L → Group.rank K ≤ s.card) ∧
    (∀ (L : Subgroup F) [Group.FG L], K ≤ L → L < H → Group.rank K ≤ Group.rank L) ∧
    ∃ f : H →* F, Function.Injective f ∧ f ≠ H.subtype ∧
      ∀ z : H, (z : F) ∈ K → f z = (z : F) := by
  refine ⟨inferInstance, inferInstance, inferInstance, K_lt_H, H_lt_top,
    free_rank 2, rank_H, rank_K, ?_, ?_, ?_, phi, phi_injective, phi_ne, phi_fixes⟩
  · rw [rank_H, rank_K]
    decide
  · rw [rank_K]
    exact generator_bound
  · rw [rank_K]
    exact fun L _ => intermediate_rank L

end Equalizer
