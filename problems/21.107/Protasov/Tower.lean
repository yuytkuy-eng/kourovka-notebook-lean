import Protasov.Selection

/-! # Heights and weights for the selected sequence -/

open Set Function
namespace Protasov.Words.Tower
variable {G : Type*} [Group G] {e : ℕ → G} (T : Tower e)

open Classical in
noncomputable def height (x : G) : ℕ := Nat.find (T.cover x)

lemma at_height (x : G) : x ∈ T.P (T.height x) := by
  classical
  exact Nat.find_spec (T.cover x)

lemma height_le {x : G} {n : ℕ} : T.height x ≤ n ↔ x ∈ T.P n := by
  classical
  exact ⟨fun h => T.inc h (T.at_height x), fun h => Nat.find_min' (T.cover x) h⟩

lemma finite_rank (m : ℕ) : {x | T.height x - 1 ≤ m}.Finite := by
  refine (T.fin (m+1)).subset ?_
  intro x hx
  change T.height x - 1 ≤ m at hx
  exact T.height_le.mp (by omega)

/-- An expression with keys in A can have a nonidentity value only at a
level introduced by one of these keys. -/
lemma rank_mem {A : Set ℕ} {n : ℕ} {f : Expr G} (hf : f ∈ W e A 0 n) (hx : f T.a ≠ 1) :
    T.height (f T.a) - 1 ∈ A := by
  induction n generalizing f with
  | zero =>
    change f = 1 at hf
    exact (hx (hf ▸ rfl)).elim
  | succ n ih =>
    have hall := mono e (subset_univ A) le_rfl hf
    have htop := T.height_le.mpr (T.values n f hall)
    by_cases h : n ∈ A ∧ f T.a ∉ T.P n
    · have hgt := mt T.height_le.mp h.2
      rw [show T.height (f T.a) - 1 = n by omega]
      exact h.1
    have he : f T.a = f (update T.a n 1) := by
      by_cases ha : n ∈ A
      · exact T.preserve n f hall (Classical.byContradiction fun hn => h ⟨ha, hn⟩)
      · refine agree e hf ?_
        intro i hi _
        exact (update_of_ne (show i ≠ n from fun hn => ha (hn ▸ hi)) 1 T.a).symm
    obtain ⟨g, hg, hg'⟩ := erase e hf (u := update T.a n 1)
      (by rw [zero_add, update_self])
    have he' : g T.a = f T.a := by
      refine Eq.trans (agree e hg ?_) (hg'.trans he.symm)
      intro i _ hi
      exact (update_of_ne (by omega : i ≠ n) _ _).symm
    rw [← he'] at hx ⊢
    exact ih hg hx

noncomputable def weightAt : ℕ → G → ℕ := by
  classical
  exact Nat.rec (fun _ => 0) fun n w x =>
    if x ∈ T.P n then w x else w (x * (T.a n)⁻¹) + 1

noncomputable def weight (x : G) := T.weightAt (T.height x) x

lemma weight_stable {x : G} {n : ℕ} (h : x ∈ T.P n) :
    T.weightAt n x = T.weight x := by
  have hn := T.height_le.mpr h
  clear h
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hx := T.height_le.mp hn
    classical
    change (if x ∈ T.P n then T.weightAt n x else T.weightAt n (x * (T.a n)⁻¹) + 1) = _
    rw [if_pos hx, ih]

lemma weight_step {x : G} {n : ℕ} (hx : x ∈ T.P n) :
    T.weight (x * T.a n) = T.weight x + 1 := by
  classical
  obtain ⟨hnot, hin⟩ := T.fresh n x hx
  have he : T.height (x * T.a n) = n + 1 := by
    have h1 := mt T.height_le.mp hnot
    have h2 := T.height_le.mpr hin
    omega
  unfold weight
  rw [he]
  change (if x * T.a n ∈ T.P n then T.weightAt n (x * T.a n)
    else T.weightAt n (x * T.a n * (T.a n)⁻¹) + 1) = T.weight x + 1
  rw [if_neg hnot, mul_inv_cancel_right, T.weight_stable hx]

end Protasov.Words.Tower
