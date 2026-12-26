import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# A finite-to-one map obstructing expansive sequences

If every member of a free ultrafilter on the natural numbers contains
the ranks of all but the rank-zero points of a neighbourhood, no point-finite
sequence of finite sets can eventually hit every such neighbourhood.
-/

open Set Filter

namespace Protasov

/-- All nonempty open sets are hit by all sufficiently late terms. -/
def HitsOpen {X : Type*} [TopologicalSpace X] (F : ℕ → Set X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ m : ℕ, ∀ n > m, (F n ∩ U).Nonempty

/-- The sequence in Problem 21.107. We allow empty individual terms. -/
def Expansive {X : Type*} [TopologicalSpace X] (F : ℕ → Set X) : Prop :=
  (∀ n, (F n).Finite) ∧ (Pairwise fun i j => Disjoint (F i) (F j)) ∧ HitsOpen F

/-- Each point is absent after some index, which may depend on the point. -/
def PointFinite {X : Type*} (F : ℕ → Set X) : Prop :=
  ∀ x, ∀ᶠ n in atTop, x ∉ F n

lemma pointFinite_of_disjoint {X : Type*} {F : ℕ → Set X}
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) : PointFinite F := by
  intro x
  by_cases h : ∃ i, x ∈ F i
  · obtain ⟨i, hi⟩ := h
    exact (eventually_gt_atTop i).mono fun _ hij =>
      Set.disjoint_left.mp (hd (ne_of_lt hij)) hi
  · exact Eventually.of_forall fun i hi => h ⟨i, hi⟩

section
variable {X : Type*} (r : X → ℕ) (hr : ∀ m, {x | r x ≤ m}.Finite)
include hr

lemma escape {F : ℕ → Set X} (hp : PointFinite F) (m : ℕ) :
    ∃ N, ∀ n ≥ N, ∀ x ∈ F n, m < r x := by
  have h : ∀ᶠ n in atTop, ∀ x ∈ {x : X | r x ≤ m}, x ∉ F n :=
    (eventually_all_finite (hr m)).mpr fun x _ => hp x
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact ⟨N, fun n hn x hx => lt_of_not_ge (fun hm => hN n hn x hm hx)⟩

/-- Thin a sequence so that the ranks in an earlier term are strictly
smaller than all ranks in a later one. Empty terms cause no problem. -/
lemma separated {F : ℕ → Set X} (hf : ∀ i, (F i).Finite) (hp : PointFinite F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i j, i < j → ∀ x ∈ F (φ i), ∀ y ∈ F (φ j), r x < r y := by
  have next : ∀ i, ∃ j, i < j ∧
      ∀ n ≥ j, ∀ x ∈ F i, ∀ y ∈ F n, r x < r y := by
    intro i
    obtain ⟨m, hm⟩ := ((hf i).image r).bddAbove
    obtain ⟨N, hN⟩ := escape r hr hp m
    refine ⟨max (i + 1) N, by omega, ?_⟩
    intro n hn x hx y hy
    exact lt_of_le_of_lt (hm (mem_image_of_mem r hx)) (hN n (by omega) y hy)
  choose step hstep using next
  let φ : ℕ → ℕ := Nat.rec 0 (fun _ prev => step prev)
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ (fun i => (hstep (φ i)).1)
  refine ⟨φ, hφ, ?_⟩
  intro i j hij
  exact (hstep (φ i)).2 (φ j) (hφ.monotone (Nat.succ_le_of_lt hij))

variable (U : Set ℕ → Set X)
  (hu : ∀ A, ∀ x ∈ U A, 0 < r x → r x ∈ A)
include hu

lemma hit_large {F : ℕ → Set X} (hp : PointFinite F)
    (hh : ∀ A ∈ hyperfilter ℕ, ∃ m : ℕ, ∀ n > m, (F n ∩ U A).Nonempty)
    {A : Set ℕ} (hA : A ∈ hyperfilter ℕ) :
    ∃ N, ∀ n > N, ∃ x ∈ F n, r x ∈ A := by
  obtain ⟨k, hk⟩ := escape r hr hp 0
  obtain ⟨m, hm⟩ := hh A hA
  refine ⟨max k m, ?_⟩
  intro n hn
  obtain ⟨x, hx, hb⟩ := hm n (by omega)
  exact ⟨x, hx, hu A x hb (hk n (by omega) x hx)⟩

/-- One fixed member of the family is missed at arbitrarily large indices. -/
theorem missed {F : ℕ → Set X} (hf : ∀ i, (F i).Finite) (hp : PointFinite F) :
    ∃ A ∈ hyperfilter ℕ, ∀ m : ℕ, ∃ n > m, F n ∩ U A = ∅ := by
  by_contra! hn
  have hh : ∀ A ∈ hyperfilter ℕ, ∃ m : ℕ, ∀ n > m, (F n ∩ U A).Nonempty := by
    intro A hA
    obtain ⟨m, hm⟩ := hn A hA
    exact ⟨m, hm⟩
  obtain ⟨φ, hφ, hs⟩ := separated r hr hf hp
  let E : Set ℕ := {k | ∃ i : ℕ, ∃ x ∈ F (φ (2 * i)), r x = k}
  have hid : ∀ i, i ≤ φ i := fun i => hφ.id_le i
  rcases (hyperfilter ℕ).mem_or_compl_mem E with he | he
  · obtain ⟨N, hN⟩ := hit_large r hr U hu hp hh he
    have hl := hid (2 * N + 1)
    obtain ⟨y, hy, i, x, hx, heq⟩ := hN (φ (2 * N + 1)) (by omega)
    rcases lt_or_ge (2 * i) (2 * N + 1) with h | h
    · exact (ne_of_lt (hs _ _ h x hx y hy)) heq
    · exact (ne_of_lt (hs (2 * N + 1) (2 * i) (by omega) y hy x hx)) heq.symm
  · obtain ⟨N, hN⟩ := hit_large r hr U hu hp hh he
    have hl := hid (2 * (N + 1))
    obtain ⟨x, hx, hnot⟩ := hN (φ (2 * (N + 1))) (by omega)
    exact hnot ⟨N + 1, x, hx, rfl⟩

end
end Protasov
