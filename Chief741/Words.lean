import Chief741.Serial
import Mathlib.GroupTheory.FreeGroup.Basic

namespace Chief741
open Subgroup
variable {G H : Type*} [Group G] [Group H] {D E : Subgroup G}

theorem map_orbit (f : G →* H) :
    (orbitSub D E).map f = orbitSub (D.map f) (E.map f) := by
  apply le_antisymm
  · rw [map_le_iff_le_comap]
    apply (closure_le _).mpr
    rintro _ ⟨g,hg,b,hb,rfl⟩
    change f (g * b * g⁻¹) ∈ orbitSub (D.map f) (E.map f)
    rw [map_mul,map_mul,map_inv]
    exact conj_in (mem_map.mpr ⟨_,hg,rfl⟩) (mem_map.mpr ⟨_,hb,rfl⟩)
  · apply (closure_le _).mpr
    rintro _ ⟨_,⟨g,hg,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact mem_map.mpr ⟨_,conj_in hg hb,by rw [map_mul,map_mul,map_inv]⟩

theorem fg_map (f : G →* H) (h : D.FG) : (D.map f).FG := by
  obtain ⟨s,rfl,hs⟩ := (fg_iff D).mp h
  exact (fg_iff _).mpr ⟨_, (f.map_closure s).symm,hs.image _⟩

theorem Local.comap {B : Subgroup H} (h : Local B) (f : G →* H) : Local (B.comap f) := by
  intro E fg l
  rw [← map_le_iff_le_comap]
  apply h _ (fg_map f fg)
  have a := Subgroup.map_mono (f := f) l
  rw [map_orbit] at a
  exact a.trans (orb_mono (map_comap_le _ _) le_rfl)

variable {I J : Type*}
abbrev Words (I J : Type*) := FreeGroup (I ⊕ J)

def constants (I J : Type*) : Subgroup (Words I J) :=
  closure (Set.range (fun j : J => FreeGroup.of (Sum.inr j : I ⊕ J)))

/-- A product of conjugates of constants and their inverses. -/
def laws (I J : Type*) : Subgroup (Words I J) := orbitSub (constants I J) ⊤

def ev (y : I → G) (a : J → G) : Words I J →* G :=
  FreeGroup.lift (Sum.elim y a)

@[simp] theorem ev_var (y : I → G) (a : J → G) (i : I) :
    ev y a (FreeGroup.of (.inl i)) = y i := FreeGroup.lift.of

@[simp] theorem ev_const (y : I → G) (a : J → G) (j : J) :
    ev y a (FreeGroup.of (.inr j)) = a j := FreeGroup.lift.of

theorem ev_natural (y : I → G) (a : J → G) (f : G →* H) (w : Words I J) :
    f (ev y a w) = ev (f ∘ y) (f ∘ a) w := by
  have h : f.comp (ev y a) = ev (f ∘ y) (f ∘ a) := by
    apply FreeGroup.ext_hom
    rintro (i|j) <;> simp
  exact DFunLike.congr_fun h w

theorem const_map (y : I → G) (a : J → G) :
    (constants I J).map (ev y a) = closure (Set.range a) := by
  unfold constants
  rw [MonoidHom.map_closure,← Set.range_comp]
  simp [Function.comp_def]

theorem letters_map (y : I → G) (a : J → G) :
    (⊤ : Subgroup (Words I J)).map (ev y a) =
      closure (Set.range a) ⊔ closure (Set.range y) := by
  rw [← MonoidHom.range_eq_map,ev,FreeGroup.lift.range_eq_closure,← closure_union]
  congr 1
  ext g
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact .inr ⟨i,rfl⟩
    · exact .inl ⟨j,rfl⟩
  · rintro (⟨j,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inr j,rfl⟩
    · exact ⟨.inl i,rfl⟩

theorem laws_map (y : I → G) (a : J → G) :
    (laws I J).map (ev y a) =
      orbitSub (closure (Set.range a)) (closure (Set.range a) ⊔ closure (Set.range y)) := by
  rw [laws,map_orbit,const_map,letters_map]

theorem fg_range (a : I → G) [Finite I] : (closure (Set.range a)).FG :=
  (fg_iff _).mpr ⟨_,rfl,Set.finite_range _⟩

/-- Closure of a serial subgroup under solutions of (2.3). -/
theorem solution_mem [Finite I] [Finite J] {B : Subgroup G} (s : Serial B)
    (y : I → G) (a : J → G) (ha : ∀ j, a j ∈ B)
    (w : I → laws I J) (h : ∀ i, y i = ev y a (w i)) : ∀ i, y i ∈ B := by
  let A := closure (Set.range a)
  let Y := closure (Set.range y)
  have ab : A ≤ B := (closure_le _).mpr (by rintro _ ⟨j,rfl⟩; exact ha j)
  have k : Y ≤ orbitSub B (A ⊔ Y) := by
    apply (closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    have e : y i ∈ (laws I J).map (ev y a) := ⟨_,(w i).2,(h i).symm⟩
    rw [laws_map] at e
    exact orb_mono ab le_rfl e
  have l : A ⊔ Y ≤ B := s.localCriterion _ (fg_sup (fg_range a) (fg_range y))
    (sup_le (ab.trans base_le) k)
  exact fun i => l ((le_sup_right : Y ≤ A ⊔ Y) (subset_closure (Set.mem_range_self i)))

/-- A complete separating central filtration, stated solely via quotient maps.
The index 0 corresponds to the full group. -/
structure Tower (G : Type*) [Group G] where
  R : ℕ → Type
  [grp : ∀ i, Group (R i)]
  red : ∀ i, G →* R i
  start : ∀ x y, red 0 x = red 0 y
  down : ∀ {i j}, i ≤ j → ∀ {x y}, red j x = red j y → red i x = red i y
  sep : ∀ {x y}, (∀ i, red i x = red i y) → x = y
  step : ∀ i x y b, red i x = red i y →
    red (i+1) (x * b * x⁻¹) = red (i+1) (y * b * y⁻¹)
  complete : ∀ z : ℕ → G, (∀ i, red i (z i) = red i (z (i+1))) →
    ∃ x, ∀ i, red i x = red i (z i)

attribute [instance] Tower.grp

namespace Tower
variable (t : Tower G)

theorem contract (a : J → G) (x y : I → G) (i : ℕ)
    (h : ∀ j, t.red i (x j) = t.red i (y j)) (w : laws I J) :
    t.red (i+1) (ev x a w) = t.red (i+1) (ev y a w) := by
  have he (u : Words I J) : t.red i (ev x a u) = t.red i (ev y a u) := by
    rw [ev_natural,ev_natural,show (t.red i) ∘ x = (t.red i) ∘ y from funext h]
  have hc : ∀ u ∈ constants I J, ev x a u = ev y a u := by
    intro u hu
    unfold constants at hu
    induction hu using closure_induction with
    | mem z hz => obtain ⟨j,rfl⟩ := hz; simp
    | one => simp
    | inv _ _ ih => rw [map_inv,map_inv,ih]
    | mul _ _ _ _ ih ij => rw [map_mul,map_mul,ih,ij]
  obtain ⟨w,hw⟩ := w
  change t.red _ (ev x a w) = t.red _ (ev y a w)
  unfold laws orbitSub at hw
  induction hw using closure_induction with
  | mem z hz =>
    obtain ⟨g,_,b,hb,rfl⟩ := hz
    simp only [map_mul (ev x a),map_inv (ev x a),map_mul (ev y a),map_inv (ev y a),hc b hb]
    exact t.step _ _ _ _ (he g)
  | one => simp
  | inv _ _ ih => simp only [map_inv,ih]
  | mul _ _ _ _ ih ij => simp only [map_mul,ih,ij]

include t

theorem unique (a : J → G) (w : I → laws I J) {x y : I → G}
    (hx : ∀ j, x j = ev x a (w j)) (hy : ∀ j, y j = ev y a (w j)) : x = y := by
  have e (n : ℕ) : ∀ j, t.red n (x j) = t.red n (y j) := by
    induction n with
    | zero => exact fun _ => t.start _ _
    | succ n ih =>
      intro j
      rw [hx j,hy j]
      exact t.contract a x y n ih _
  exact funext fun j => t.sep fun i => e i j

/-- Lemma 2.4. A left constant bᵢ is absorbed as the first factor of the law. -/
theorem solve (a : J → G) (w : I → laws I J) :
    ∃! y : I → G, ∀ j, y j = ev y a (w j) := by
  let F := fun y : I → G => fun j => ev y a (w j)
  let z : ℕ → I → G := Nat.rec (motive := fun _ => I → G) 1 (fun _ y => F y)
  have h (i : ℕ) : ∀ j, t.red i (z i j) = t.red i (z (i+1) j) := by
    induction i with
    | zero => exact fun _ => t.start _ _
    | succ i ih => exact fun j => t.contract a (z i) (z (i+1)) i ih (w j)
  choose y hy using fun j => t.complete (fun i => z i j) (fun i => h i j)
  have fix : ∀ j, y j = ev y a (w j) := by
    intro j
    apply t.sep
    rintro (_|i)
    · exact t.start _ _
    · exact (hy j (i+1)).trans (t.contract a _ _ i (fun k => (hy k i).symm) (w j))
  exact ⟨y,fix,fun _ h' => t.unique a w h' fix⟩

end Tower
end Chief741
