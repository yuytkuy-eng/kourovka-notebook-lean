import Chief741.Chief

noncomputable section
namespace Chief741
open Subgroup
variable {I J G : Type*} [Group G] {D : Subgroup G}

private theorem ev_inside (y : I → G) (a : J → G) (hy : ∀ i, y i ∈ D)
    (ha : ∀ j, a j ∈ D) (w : Words I J) : ev y a w ∈ D := by
  have h : (⊤ : Subgroup (Words I J)).map (ev y a) ≤ D := by
    rw [letters_map]
    apply sup_le <;> apply (closure_le _).mpr
    · rintro _ ⟨j,rfl⟩; exact ha j
    · rintro _ ⟨i,rfl⟩; exact hy i
  exact h ⟨w,mem_top _,rfl⟩

private theorem ev_comm (ab : ∀ x ∈ D, ∀ y ∈ D, x*y = y*x)
    (x y : I → G) (a : J → G) (hx : ∀ i, x i ∈ D) (hy : ∀ i, y i ∈ D)
    (ha : ∀ j, a j ∈ D) {w : Words I J} (hw : w ∈ laws I J) :
    ev x a w = ev y a w := by
  have e (b : Words I J) (hb : b ∈ constants I J) : ev x a b = ev y a b := by
    apply MonoidHom.eqOn_closure (s := Set.range (fun j : J =>
      FreeGroup.of (.inr j : I ⊕ J))) _ (show b ∈ constants I J from hb)
    rintro _ ⟨j,rfl⟩
    simp
  have k (z : I → G) (hz : ∀ i, z i ∈ D) (g b : Words I J) :
      ev z a (g*b*g⁻¹) = ev z a b := by
    rw [map_mul,map_mul,map_inv,ab _ (ev_inside z a hz ha g) _ (ev_inside z a hz ha b),
      mul_inv_cancel_right]
  unfold laws orbitSub at hw
  induction hw using Subgroup.closure_induction with
  | mem _ h =>
    obtain ⟨g,_,b,hb,rfl⟩ := h
    rw [k x hx,k y hy,e b hb]
  | one => simp
  | mul _ _ _ _ ih ij => rw [map_mul,map_mul,ih,ij]
  | inv _ _ ih => rw [map_inv,map_inv,ih]

theorem serial_commutative (t : Tower G) (fg : D.FG)
    (ab : ∀ x ∈ D, ∀ y ∈ D, x*y = y*x) : Serial D := by
  have le : hull D ≤ D := by
    intro x hx
    obtain ⟨s,hs,fs⟩ := (fg_iff D).mp fg
    letI : Finite s := fs
    let a := (Subtype.val : s → G)
    have c : Subgroup.closure (Set.range a) = D := by
      rwa [show Set.range a = s from Subtype.range_coe]
    rw [← c] at hx
    obtain ⟨n,y,w,h,⟨i,rfl⟩⟩ := in_system a hx
    let z := fun j => ev (1 : Fin n → G) a (w j)
    have m : ∀ i, z i ∈ D := fun j => ev_inside _ _ (fun _ => D.one_mem)
      (fun j => (c.le (subset_closure (Set.mem_range_self j)))) _
    have sol : ∀ j, z j = ev z a (w j) := fun j => ev_comm ab _ _ _ (fun _ => D.one_mem)
      m (fun j => c.le (subset_closure (Set.mem_range_self j))) (w j).2
    rw [t.unique a w h sol]
    exact m i
  exact (le_antisymm le le_hull) ▸ serial_hull D

/-- Remark 6.2, first assertion. -/
theorem serial_cyclic {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) (g : P p n) :
    Serial (zpowers g) := by
  apply serial_commutative (padicTower p n hn)
  · rw [zpowers_eq_closure]; exact fg_one g
  · intro x hx y hy
    obtain ⟨a,rfl⟩ := mem_zpowers_iff.mp hx
    obtain ⟨b,rfl⟩ := mem_zpowers_iff.mp hy
    rw [← zpow_add,← zpow_add,add_comm]

variable (p n : ℕ) [Fact p.Prime]

def integerRoot : Multiplicative ℤ →* P p n := MonoidHom.mk'
  (fun z => ⟨upper ((p : ℤ_[p])^n * (z.toAdd : ℤ_[p])),upper_mem (dvd_mul_right _ _)⟩)
  (by
    intro x y
    apply Subtype.ext
    change upper _ = upper _ * upper _
    rw [upper_mul,show (x*y).toAdd = x.toAdd + y.toAdd from rfl,Int.cast_add,mul_add])

theorem root_injective : Function.Injective (integerRoot p n) := by
  intro x y e
  have m : (p : ℤ_[p])^n * (x.toAdd : ℤ_[p]) = (p : ℤ_[p])^n * (y.toAdd : ℤ_[p]) :=
    congrArg (fun a : P p n => a.val 0 1) e
  exact Multiplicative.toAdd.injective (Int.cast_injective
    (mul_left_cancel₀ (pow_ne_zero _ (p_ne_zero _)) m))

/-- The same serial subgroup maps onto cyclic groups of every finite order. -/
theorem cyclic_quotients (hn : 1 ≤ n) :
    ∃ U : Subgroup (P p n), Serial U ∧ Nonempty (U ≃* Multiplicative ℤ) ∧
    ∀ m : ℕ, 0 < m → ∃ f : U →* Multiplicative (ZMod m), Function.Surjective f := by
  let f := integerRoot p n
  let e := (MonoidHom.ofInjective (root_injective p n)).symm
  have eq : f.range = zpowers (f (Multiplicative.ofAdd 1)) := by
    apply le_antisymm
    · rintro _ ⟨a,rfl⟩
      refine mem_zpowers_iff.mpr ⟨a.toAdd,?_⟩
      rw [← map_zpow]
      exact congrArg f (Multiplicative.toAdd.injective (by simp))
    · exact zpowers_le.mpr ⟨_,rfl⟩
  have fg : f.range.FG := by rw [eq,zpowers_eq_closure]; exact fg_one _
  have ser : Serial f.range := by
    apply serial_commutative (padicTower p n hn) fg
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    rw [← map_mul,← map_mul,mul_comm]
  refine ⟨f.range,ser,⟨e⟩,fun m _ => ?_⟩
  let h := AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod m))
  refine ⟨h.comp e.toMonoidHom,?_⟩
  intro x
  obtain ⟨k,hk⟩ := ZMod.intCast_surjective x.toAdd
  refine ⟨e.symm (Multiplicative.ofAdd k),?_⟩
  change h (e (e.symm _)) = x
  rw [e.apply_symm_apply]
  exact Multiplicative.toAdd.injective hk

end Chief741
