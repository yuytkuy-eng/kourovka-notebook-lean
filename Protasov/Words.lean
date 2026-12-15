import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite sets of group words for the noncommutative construction

At level k, one may use X_k if k belongs to A. One may also multiply,
invert or conjugate expressions from the next level. The depth bound n
ensures that only variables in [k, k+n) occur.
-/

open Set Filter
namespace Protasov.Words

abbrev Expr (G : Type*) := (ℕ → G) → G
variable {G : Type*} [Group G] (e : ℕ → G)

def proj (k : ℕ) : Expr G := fun v => v k
def conj (a : G) (f : Expr G) : Expr G := fun v => a * f v * a⁻¹

def W (A : Set ℕ) : ℕ → ℕ → Set (Expr G)
  | _, 0 => {1}
  | k, n+1 =>
    {1} ∪ ({f | k ∈ A ∧ f = proj k} ∪
      (image2 (· * ·) (W A (k+1) n) (W A (k+1) n) ∪
        ((fun f => f⁻¹) '' W A (k+1) n ∪ conj (e k) '' W A (k+1) n)))

variable {k n m : ℕ} {A B : Set ℕ} {f : Expr G}

lemma unit_mem (A : Set ℕ) (k n : ℕ) : 1 ∈ W e A k n := by
  cases n with
  | zero => exact rfl
  | succ => exact Or.inl rfl

lemma finite (A : Set ℕ) (k n : ℕ) : (W e A k n).Finite := by
  induction n generalizing k with
  | zero => exact finite_singleton _
  | succ n ih =>
    have hf := ih (k+1)
    have hs : {f : Expr G | k ∈ A ∧ f = proj k}.Finite :=
      (finite_singleton _).subset (fun _ h => h.2)
    exact (finite_singleton _).union (hs.union
      ((hf.image2 (· * ·) hf).union ((hf.image _).union (hf.image _))))

lemma continuous [TopologicalSpace G] [IsTopologicalGroup G]
    (h : f ∈ W e A k n) : Continuous f := by
  induction n generalizing k f with
  | zero =>
    change f = 1 at h
    rw [h]
    exact continuous_const
  | succ n ih =>
    rcases h with h | ⟨_, rfl⟩ | ⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      exact continuous_const
    · exact continuous_apply k
    · exact (ih hu).mul (ih hv)
    · exact (ih hu).inv
    · exact (continuous_const.mul (ih hu)).mul continuous_const

lemma mono (hab : A ⊆ B) (hle : n ≤ m) : W e A k n ⊆ W e B k m := by
  induction n generalizing m k with
  | zero =>
    exact singleton_subset_iff.mpr (unit_mem e _ _ _)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have sub := ih (k := k+1) (m := m) (by omega)
      intro f h
      rcases h with h | ⟨ha, rfl⟩ | ⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hab ha, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨u, sub hu, v, sub hv, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, sub hu, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, sub hu, rfl⟩)))

lemma agree (h : f ∈ W e A k n) {u v : ℕ → G}
    (he : ∀ i ∈ A, i < k+n → u i = v i) : f u = f v := by
  induction n generalizing k f with
  | zero =>
    change f = 1 at h
    rw [h]
    rfl
  | succ n ih =>
    have hh : ∀ i ∈ A, i < k+1+n → u i = v i := fun i hi hl => he i hi (by omega)
    rcases h with h | ⟨ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
      rfl
    · exact he k ha (by omega)
    · exact congrArg₂ (· * ·) (ih ha hh) (ih hb hh)
    · exact congrArg Inv.inv (ih ha hh)
    · exact congrArg (fun y => e k * y * (e k)⁻¹) (ih ha hh)

/-- Replacing the final variable by the identity lowers the required depth. -/
lemma erase (h : f ∈ W e A k (n+1)) {u : ℕ → G} (hu : u (k+n) = 1) :
    ∃ g ∈ W e A k n, g u = f u := by
  induction n generalizing k f with
  | zero =>
    refine ⟨1, unit_mem e _ _ _, ?_⟩
    rcases h with h | ⟨_, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [Set.mem_singleton_iff.mp h]
    · exact hu.symm
    · change a = 1 at ha
      change b = 1 at hb
      simp [ha, hb]
    · change a = 1 at ha
      simp [ha]
    · change a = 1 at ha
      simp [ha, conj]
  | succ n ih =>
    have hh : u (k+1+n) = 1 := by rwa [show k+1+n = k+(n+1) by omega]
    rcases h with h | ⟨ha, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · exact ⟨_, Or.inl h, rfl⟩
    · exact ⟨_, Or.inr (Or.inl ⟨ha, rfl⟩), rfl⟩
    · obtain ⟨x, hx, ex⟩ := ih ha hh
      obtain ⟨y, hy, ey⟩ := ih hb hh
      exact ⟨x*y, Or.inr (Or.inr (Or.inl ⟨_, hx, _, hy, rfl⟩)), congrArg₂ (· * ·) ex ey⟩
    · obtain ⟨x, hx, ex⟩ := ih ha hh
      exact ⟨x⁻¹, Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hx, rfl⟩))), congrArg Inv.inv ex⟩
    · obtain ⟨x, hx, ex⟩ := ih ha hh
      exact ⟨conj (e k) x, Or.inr (Or.inr (Or.inr (Or.inr ⟨_, hx, rfl⟩))),
        congrArg (fun y => e k * y * (e k)⁻¹) ex⟩

end Protasov.Words
