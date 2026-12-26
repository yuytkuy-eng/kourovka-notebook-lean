import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Two maps from a rank-three free group to a rank-two free group

The words are the rank-three instance of Lei and Zhang, arXiv:2604.24502v2,
Proposition 3.3 and Construction 4.1. No result from that paper is assumed.
-/

namespace Equalizer

open FreeGroup (of lift of_injective)
open Equiv

abbrev D := FreeGroup (Fin 3)
abbrev F := FreeGroup (Fin 2)

def t : D := of 0
def x : D := of 1
def y : D := of 2
def a : F := of 0
def b : F := of 1

def u : F := (a⁻¹ * b) ^ 2
def v : F := ((a ^ 2)⁻¹ * b ^ 2) ^ 2

def g : D →* F := lift ![a, u, v]
def h : D →* F := lift ![b, u, v]

@[simp] theorem g_t : g t = a := by simp [g, t]
@[simp] theorem g_x : g x = u := by simp [g, x]
@[simp] theorem g_y : g y = v := by simp [g, y]
@[simp] theorem h_t : h t = b := by simp [h, t]
@[simp] theorem h_x : h x = u := by simp [h, x]
@[simp] theorem h_y : h y = v := by simp [h, y]

theorem a_ne_b : a ≠ b := fun e => (by decide : (0 : Fin 2) ≠ 1) (of_injective e)

def conjWord (p q : D) := p * q * p⁻¹

/-- The four generators in the domain. -/
def words : Fin 4 → D := ![x, y, conjWord t x, conjWord (t ^ 2) y]

def A : Subgroup D := Subgroup.closure (Set.range words)

theorem word_mem (i : Fin 4) : words i ∈ A :=
  Subgroup.subset_closure (Set.mem_range_self i)

theorem agree {w : D} (hw : w ∈ A) : g w = h w := by
  have base : Set.EqOn g h (Set.range words) := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact g_x.trans h_x.symm
    · exact g_y.trans h_y.symm
    · change g (conjWord t x) = h (conjWord t x)
      simp only [conjWord, map_mul, map_inv, g_t, g_x, h_t, h_x, u, pow_two]
      group
    · change g (conjWord (t ^ 2) y) = h (conjWord (t ^ 2) y)
      simp only [conjWord, map_mul, map_inv, map_pow, g_t, g_y, h_t, h_y, v, pow_two]
      group
  exact MonoidHom.eqOn_closure base hw

theorem t_not_mem : t ∉ A := by
  intro he
  exact a_ne_b (g_t.symm.trans ((agree he).trans h_t))

theorem A_ne_top : A ≠ ⊤ := fun he => t_not_mem (he.symm ▸ Subgroup.mem_top t)

/-- A permutation of states, with left multiplication by a label on the fibre. -/
def edge {S U : Type} [Group U] (p : Perm S) (f : S → U) : Perm (S × U) where
  toFun z := (p z.1, f z.1 * z.2)
  invFun z := (p.symm z.1, (f (p.symm z.1))⁻¹ * z.2)
  left_inv := by rintro ⟨s, z⟩; simp
  right_inv := by rintro ⟨s, z⟩; simp

theorem edge_apply {S U : Type} [Group U] (p : Perm S) (f : S → U) (s : S) (z : U) :
    edge p f (s,z) = (p s, f s * z) := rfl

theorem edge_inv {S U : Type} [Group U] (p : Perm S) (f : S → U) (s : S) (z : U) :
    (edge p f)⁻¹ (s,z) = (p.symm s, (f (p.symm s))⁻¹ * z) := rfl

end Equalizer
