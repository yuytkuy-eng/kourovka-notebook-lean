import Protasov.Levels

/-!
# Finite sums with restricted coefficients

The scale k caps the absolute value of digit i at floor ((i+1) / 2^k).
The first N digits are used in sums A k N. No uniqueness of expressions
is required, even in groups with torsion.
-/

open Set Filter
namespace Protasov.Levels

variable {G : Type*} [AddCommGroup G] (L : Levels G)

def Allowed (A : Set ℕ) (k i : ℕ) (z : ℤ) : Prop :=
  (i ∉ A → z = 0) ∧ z.natAbs ≤ (i + 1) / 2 ^ k

variable {A B : Set ℕ} {k l n : ℕ} {x y : G} {z w : ℤ}

lemma allowed_zero (A : Set ℕ) (k i : ℕ) : Allowed A k i 0 :=
  ⟨fun _ => rfl, Nat.zero_le _⟩

lemma Allowed.weaken (h : Allowed A k n z) (hAB : A ⊆ B) (hl : l ≤ k) :
    Allowed B l n z :=
  ⟨fun hn => h.1 (fun ha => hn (hAB ha)),
    h.2.trans (Nat.div_le_div_left (Nat.pow_le_pow_right (by decide : 0 < 2) hl)
      (Nat.pow_pos (by decide)))⟩

lemma Allowed.add (hz : Allowed A (k+1) n z) (hw : Allowed A (k+1) n w) :
    Allowed A k n (z + w) := by
  refine ⟨fun h => by rw [hz.1 h, hw.1 h, add_zero], ?_⟩
  apply (Int.natAbs_add_le z w).trans
  have h := hz.2
  have h' := hw.2
  rw [pow_succ, ← Nat.div_div_eq_div_mul] at h h'
  omega

lemma Allowed.neg (hz : Allowed A k n z) : Allowed A k n (-z) :=
  ⟨fun h => by rw [hz.1 h, neg_zero], by rw [Int.natAbs_neg]; exact hz.2⟩

lemma Allowed.bound (hz : Allowed A k n z) : z.natAbs ≤ n + 1 :=
  hz.2.trans (Nat.div_le_self _ _)

def sums (A : Set ℕ) (k : ℕ) : ℕ → Set G
  | 0 => {0}
  | n + 1 => {x | ∃ y ∈ sums A k n, ∃ z : ℤ, Allowed A k n z ∧ x = y + z • L.step n}

def ball (A : Set ℕ) (k : ℕ) : Set G := {x | ∃ n, x ∈ L.sums A k n}

lemma zero_sums (A : Set ℕ) (k n : ℕ) : (0 : G) ∈ L.sums A k n := by
  induction n with
  | zero => exact rfl
  | succ n ih => exact ⟨0, ih, 0, allowed_zero _ _ _, by simp⟩

lemma zero_ball (A : Set ℕ) (k : ℕ) : (0 : G) ∈ L.ball A k := ⟨0, rfl⟩

lemma sums_mono (A : Set ℕ) (k : ℕ) : Monotone (L.sums A k) := by
  refine monotone_nat_of_le_succ (fun n y hy => ?_)
  exact ⟨y, hy, 0, allowed_zero _ _ _, by simp⟩

lemma step_ball (ha : n ∈ A) (hk : 2 ^ k ≤ n + 1) : L.step n ∈ L.ball A k := by
  refine ⟨n+1, 0, L.zero_sums _ _ _, 1, ⟨fun h => (h ha).elim, ?_⟩, by simp⟩
  exact (Nat.one_le_div_iff (Nat.pow_pos (by decide : 0 < 2))).mpr hk

lemma ball_mono (hAB : A ⊆ B) (hl : l ≤ k) : L.ball A k ⊆ L.ball B l := by
  rintro x ⟨n, hx⟩
  refine ⟨n, ?_⟩
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact ⟨y, ih hy, z, hz.weaken hAB hl, rfl⟩

lemma ball_neg (hx : x ∈ L.ball A k) : -x ∈ L.ball A k := by
  obtain ⟨n, hx⟩ := hx
  refine ⟨n, ?_⟩
  induction n generalizing x with
  | zero =>
    change x = 0 at hx
    rw [hx, neg_zero]
    exact rfl
  | succ n ih =>
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact ⟨-y, ih hy, -z, hz.neg, by rw [neg_smul, neg_add]⟩

lemma sums_add (hx : x ∈ L.sums A (k+1) n) (hy : y ∈ L.sums A (k+1) n) :
    x + y ∈ L.sums A k n := by
  induction n generalizing x y with
  | zero =>
    change x = 0 at hx
    change y = 0 at hy
    rw [hx, hy, add_zero]
    exact rfl
  | succ n ih =>
    obtain ⟨u, hu, z, hz, rfl⟩ := hx
    obtain ⟨v, hv, w, hw, rfl⟩ := hy
    exact ⟨u + v, ih hu hv, z + w, hz.add hw, by rw [add_smul]; abel⟩

lemma ball_add (hx : x ∈ L.ball A (k+1)) (hy : y ∈ L.ball A (k+1)) :
    x + y ∈ L.ball A k := by
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  exact ⟨max n m, L.sums_add (L.sums_mono A _ (le_max_left n m) hn)
    (L.sums_mono A _ (le_max_right n m) hm)⟩

/-- Concatenating a finite expression with a tail never doubles a digit. -/
lemma append_tail (hx : x ∈ L.sums A k n) (hy : y ∈ L.ball (A ∩ Ici n) k) :
    x + y ∈ L.ball A k := by
  obtain ⟨m, hm⟩ := hy
  suffices x + y ∈ L.sums A k (max n m) from ⟨_, this⟩
  induction m generalizing y with
  | zero =>
    change y = 0 at hm
    simpa [hm] using hx
  | succ m ih =>
    obtain ⟨v, hv, z, hz, rfl⟩ := hm
    have h := ih hv
    by_cases hmn : m < n
    · have he := hz.1 (fun h' => (not_le_of_gt hmn) h'.2)
      rw [max_eq_left (by omega : m ≤ n)] at h
      rw [he, zero_smul, add_zero, max_eq_left (by omega : m + 1 ≤ n)]
      exact h
    · rw [max_eq_right (by omega : n ≤ m)] at h
      rw [max_eq_right (by omega : n ≤ m + 1)]
      exact ⟨_, h, z, hz.weaken inter_subset_left le_rfl, (add_assoc _ _ _).symm⟩

/-- The last *nonvanishing multiple* determines the level. -/
lemma sums_level (hx : x ∈ L.sums A k n) :
    x ∈ L.stage n ∧ (x = 0 ∨ L.height x - 1 ∈ A) := by
  induction n generalizing x with
  | zero =>
    change x = 0 at hx
    exact ⟨by rwa [L.start], Or.inl hx⟩
  | succ n ih =>
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨hy', hor⟩ := ih hy
    refine ⟨L.advance n y hy' z hz.bound, ?_⟩
    by_cases he : z • L.step n = 0
    · rwa [he, add_zero]
    right
    rw [L.height_add hy' hz.bound he, Nat.add_sub_cancel]
    by_contra ha
    exact he (by rw [hz.1 ha, zero_smul])

lemma index_mem (hx : x ∈ L.ball A k) (hne : x ≠ 0) : L.height x - 1 ∈ A := by
  obtain ⟨_, h⟩ := hx
  exact (L.sums_level h).2.resolve_left hne

end Protasov.Levels
