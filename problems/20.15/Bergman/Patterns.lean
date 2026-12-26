import Bergman.Diagram
import Mathlib.SetTheory.Cardinal.Finsupp

/-!
Code the large index set X by distinct subsets of I. A finite pattern is a
test on these subsets. There are just #I tests, and their sums separate
finitely supported functions on X.
-/

noncomputable section
open Classical Cardinal
namespace Bergman
universe u
variable {I X : Type u} {R : Type} [CommRing R]

abbrev Pattern (I : Type u) := Finset I × Finset I
abbrev Row (I : Type u) (R : Type) [Zero R] := Option I →₀ R
abbrev Col (X : Type u) (R : Type) [Zero R] := X →₀ R

def matchesOn (S : Set I) (t : Pattern I) : Prop :=
  ∀ i ∈ t.1, i ∈ S ↔ i ∈ t.2

variable (e : X ↪ Set I)

/-- Sum over the pattern class, implemented as an additive homomorphism. -/
def test (t : Pattern I) : Col X R →+ R :=
  Finsupp.liftAddHom fun x => if matchesOn (e x) t then AddMonoidHom.id R else 0

private theorem isolate [Nonempty I] (s : Finset X) (x : X) :
    ∃ t : Pattern I, matchesOn (e x) t ∧ ∀ y ∈ s, y ≠ x → ¬ matchesOn (e y) t := by
  have diff (y : X) : ∃ i : I, y ≠ x → ¬(i ∈ e y ↔ i ∈ e x) := by
    by_cases h : y = x
    · exact ⟨Classical.arbitrary I, fun h' => (h' h).elim⟩
    · have hh : ¬∀ i, i ∈ e y ↔ i ∈ e x := fun H => h (e.injective (Set.ext H))
      obtain ⟨i, hi⟩ := not_forall.mp hh
      exact ⟨i, fun _ => hi⟩
  choose f hf using diff
  let d := s.image f
  let t : Pattern I := (d, d.filter fun i => i ∈ e x)
  have hx : matchesOn (e x) t := by
    intro i hi
    exact ⟨fun h => Finset.mem_filter.mpr ⟨hi, h⟩, fun h => (Finset.mem_filter.mp h).2⟩
  refine ⟨t, hx, ?_⟩
  intro y hy hn h
  have hmem : f y ∈ t.1 := Finset.mem_image_of_mem f hy
  exact hf y hn ((h (f y) hmem).trans (hx (f y) hmem).symm)

theorem test_separates [Nonempty I] (v w : Col X R)
    (h : ∀ t, test e t v = test e t w) : v = w := by
  apply sub_eq_zero.mp
  apply Finsupp.ext
  intro x
  obtain ⟨t, hx, hrest⟩ := isolate e (v - w).support x
  have eq : test e t (v - w) = (v - w) x := by
    rw [test, Finsupp.liftAddHom_apply, Finsupp.sum_eq_single x]
    · simp [hx]
    · intro y hy hn
      simp [hrest y (Finsupp.mem_support_iff.mpr hy) hn]
    · intro _
      simp
  rw [← eq, map_sub, h, sub_self]
  rfl

/-- The extra coordinate none evaluates to 1 at every label. -/
def weight (x : X) : Row I R →+ R :=
  Finsupp.liftAddHom fun
    | none => AddMonoidHom.id R
    | some i => if i ∈ e x then AddMonoidHom.id R else 0

@[simp] theorem weight_none (x : X) (r : R) :
    weight e x (Finsupp.single none r) = r := by
  rw [weight, Finsupp.liftAddHom_apply_single]
  rfl

@[simp] theorem weight_some (x : X) (i : I) (r : R) :
    weight e x (Finsupp.single (some i) r) = if i ∈ e x then r else 0 := by
  rw [weight, Finsupp.liftAddHom_apply_single]
  by_cases h : i ∈ e x <;> simp [h]

private def scale (a : Row I R) (v : Col X R) : Col X R :=
  Finsupp.onFinset v.support (fun x => weight e x a * v x) (by
    intro x hx
    apply Finsupp.mem_support_iff.mpr
    exact fun h => hx (by simp [h]))

private theorem scale_apply (a : Row I R) (v : Col X R) (x : X) :
    scale e a v x = weight e x a * v x := rfl

/-- A diagonal action of the row space, bilinear in the row and column. -/
def diag : Row I R →+ Col X R →+ Col X R where
  toFun a := {
    toFun := scale e a
    map_zero' := by ext; simp [scale_apply]
    map_add' := by intros; ext; simp [scale_apply, mul_add] }
  map_zero' := by ext; simp [scale_apply]
  map_add' := by intros; ext; simp [scale_apply, add_mul]

@[simp] theorem diag_apply (a : Row I R) (v : Col X R) (x : X) :
    diag e a v x = weight e x a * v x := rfl

@[simp] theorem diag_unit (v : Col X R) : diag e (Finsupp.single none 1) v = v := by
  ext
  simp

theorem diag_bit (i : I) (x : X) :
    diag e (Finsupp.single (some i) (1 : R)) (Finsupp.single x 1) =
      if i ∈ e x then Finsupp.single x 1 else 0 := by
  ext y
  by_cases h : x = y
  · subst y
    by_cases hi : i ∈ e x <;> simp [hi]
  · by_cases hi : i ∈ e x <;> simp [Finsupp.single_apply, h, hi]

abbrev Model (e : X ↪ Set I) (R : Type) [CommRing R] := Tri (diag (R := R) e)

end Bergman
