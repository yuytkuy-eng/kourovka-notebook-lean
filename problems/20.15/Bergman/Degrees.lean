import Bergman.FiniteImages

/-!
Two different degrees are realized. The permutation degree is controlled by
the small set I. The number of finite factors is controlled by the label set X.
-/
noncomputable section
open Cardinal Classical

namespace Bergman
universe u
variable {I X Ω : Type u} {R : Type} [CommRing R]

private theorem option_size (I : Type u) [Infinite I] : #(Option I) = #I := by
  rw [mk_option, add_eq_left (aleph0_le_mk I) (one_le_aleph0.trans (aleph0_le_mk I))]

theorem space_size (I : Type u) [Infinite I] (R : Type) [CommRing R] [Finite R]
    [Nontrivial R] : #(Pattern I × Row I R × R) = #I := by
  have h := aleph0_le_mk I
  have hr : lift.{u} #R ≤ #I := (lift_lt_aleph0.mpr (mk_lt_aleph0 (α := R))).le.trans h
  have hn : lift.{u} #R ≠ 0 := fun he => mk_ne_zero R (lift_eq_zero.mp he)
  simp only [Pattern, Row, mk_prod, mk_finset_of_infinite, mk_finsupp_lift_of_infinite,
    option_size, lift_id, lift_uzero, max_eq_left hr, mul_eq_left h hr hn, mul_eq_self h]

theorem coordinate_size (I X : Type u) [Infinite I] (h : #I ≤ #X) :
    #(Option I ⊕ X) = #X := by
  rw [mk_sum, option_size, lift_id, lift_id, add_eq_right ((aleph0_le_mk I).trans h) h]

/-- Transport of a faithful permutation representation. -/
theorem transport {G : Type*} [Group G] (p : G →* Equiv.Perm Ω)
    (hp : Function.Injective p) (a : Ω ≃ I) :
    ∃ q : G →* Equiv.Perm I, Function.Injective q := by
  refine ⟨{ toFun := fun g => a.permCongr (p g)
            map_one' := ?_
            map_mul' := ?_ }, a.permCongr.injective.comp hp⟩
  · ext
    simp [Equiv.permCongr_apply]
  · intro g h
    ext
    simp [Equiv.permCongr_apply]

variable (e : X ↪ Set I)

theorem perm_upper [Infinite I] [Finite R] [Nontrivial R] :
    ∃ p : Model e R →* Equiv.Perm I, Function.Injective p := by
  obtain ⟨a⟩ := Cardinal.eq.mp (space_size I R)
  exact transport (Tri.represent (diag (R := R) e) (test e))
    (Tri.faithful (test_separates e) (Finsupp.single none 1) (diag_unit e)) a

/-- An indexed family of pairs commuting exactly off the diagonal
forces a lower bound on the size of the permutation domain. -/
theorem pairs_bound [Infinite I] (s t : I → Equiv.Perm Ω)
    (h : ∀ i j, s i * t j = t j * s i ↔ i ≠ j) : #I ≤ #Ω := by
  have witness (i : I) : ∃ p, s i (t i p) ≠ t i (s i p) := by
    by_contra! hh
    exact (h i i).mp (Equiv.Perm.ext hh) rfl
  choose p hp using witness
  let code (i : I) := (p i, s i (p i), t i (p i), s i (t i (p i)))
  have inj : Function.Injective code := by
    intro i j he
    by_contra ne
    simp only [code, Prod.mk.injEq] at he
    obtain ⟨h0, h1, h2, h3⟩ := he
    apply hp j
    calc
      s j (t j (p j)) = s i (t i (p i)) := h3.symm
      _ = s i (t j (p i)) := by rw [h2, h0]
      _ = t j (s i (p i)) := DFunLike.congr_fun ((h i j).mpr ne) (p i)
      _ = t j (s j (p j)) := by rw [h1]
  haveI : Infinite Ω := by
    refine ⟨fun hfin => ?_⟩
    letI : Finite Ω := hfin
    exact not_lt_of_ge (aleph0_le_mk I) (mk_lt_aleph0_iff.mpr (Finite.of_injective code inj))
  simpa only [mk_prod, lift_id, mul_eq_self (aleph0_le_mk Ω)] using mk_le_of_injective inj

theorem perm_lower [Infinite I] [Nontrivial R]
    (full : ∀ i : I, ∃ x, e x = {i}) (p : Model e R →* Equiv.Perm Ω)
    (hp : Function.Injective p) : #I ≤ #Ω := by
  choose x hx using full
  apply pairs_bound (fun i => p (gen e R (x i))) (fun i => p (probe e R i))
  intro i j
  have hn : p (mark e R (x i)) ≠ 1 := fun he =>
    mark_ne e (x i) (hp (he.trans p.map_one.symm))
  rw [read_bit e p (x i) hn j, hx i, Set.mem_singleton_iff, ne_comm]

/-- Enlarge a coding family by the singletons without changing its size. -/
theorem labels (I Y : Type u) [Infinite I] (h₁ : #I ≤ #Y) (h₂ : #Y ≤ 2 ^ #I) :
    ∃ e : Y ↪ Set I, ∀ i : I, ∃ x, e x = {i} := by
  rw [← mk_set] at h₂
  obtain ⟨f⟩ := (le_def Y (Set I)).mp h₂
  let p : I ⊕ Y → Set I := Sum.elim (fun i => {i}) f
  let U := Set.range p
  have lower : #Y ≤ #U := by
    let g (y : Y) : U := ⟨f y, Sum.inr y, rfl⟩
    exact mk_le_of_injective (f := g) fun _ _ he => f.injective (congrArg Subtype.val he)
  have upper : #U ≤ #Y := by
    have le : #U ≤ #(I ⊕ Y) := mk_range_le
    simpa only [mk_sum, lift_id, add_eq_right ((aleph0_le_mk I).trans h₁) h₁] using le
  obtain ⟨a⟩ := Cardinal.eq.mp (le_antisymm lower upper)
  refine ⟨⟨fun y => (a y).val, fun _ _ he => a.injective (Subtype.ext he)⟩, ?_⟩
  intro i
  let z : U := ⟨{i}, Sum.inl i, rfl⟩
  exact ⟨a.symm z, congrArg Subtype.val (a.apply_symm_apply z)⟩
end Bergman
