import Chief741.Words
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Set.Countable
import Mathlib.Data.Fintype.Pigeonhole

namespace Chief741
open Subgroup
variable {G S I J : Type*} [Group G] [Group S] {B : Subgroup G}

theorem letter_mem (I : Type*) (j : J) :
    FreeGroup.of (.inr j) ∈ laws I J :=
  base_le (B := constants I J) (subset_closure (Set.mem_range_self j))

/-- The inverse word map on a quotient is surjective even before using finiteness. -/
theorem quotient_surj (t : Tower G) (s : Serial B) (f : B →* S)
    (hf : Function.Surjective f) [Finite I] [Finite S] (w : I → laws I S) :
    Function.Surjective (fun y : I → S => fun i => y i * (ev y id (w i))⁻¹) := by
  intro b
  let c : S → B := Function.surjInv hf
  let a := B.subtype ∘ c
  let v : I → laws I S := fun i => ⟨_,(laws I S).mul_mem (letter_mem I (b i)) (w i).2⟩
  obtain ⟨y,hy,_⟩ := t.solve a v
  have m := solution_mem s y a (fun j => (c j).2) v hy
  let z : I → B := fun i => ⟨y i,m i⟩
  have k (i : I) : z i = ev z c (v i) := by
    apply Subtype.ext
    exact (hy i).trans (ev_natural z c B.subtype (v i)).symm
  refine ⟨f ∘ z,funext fun i => ?_⟩
  change f (z i) * _ = _
  have e := congrArg f (k i)
  rw [ev_natural, show f ∘ c = id from funext (Function.surjInv_eq hf)] at e
  rw [e]
  simp [v]

theorem stable_term_trivial [Finite S] (t : Tower G) (s : Serial B) (f : B →* S)
    (hf : Function.Surjective f) (L : Subgroup S) (h : L ≤ ⁅L,⊤⁆) : L = ⊥ := by
  let y := (Subtype.val : L → S)
  let z : L → S := fun _ => 1
  let A : Subgroup (Words L S) := laws L S ⊓ (ev z id).ker
  have le : L ≤ A.map (ev y id) := by
    apply h.trans
    apply commutator_le.mpr
    intro p hp q _
    let x : Words L S := FreeGroup.of (.inl ⟨p,hp⟩)
    let a : Words L S := FreeGroup.of (.inr q)
    have ha : a ∈ constants L S := subset_closure (Set.mem_range_self q)
    refine ⟨x * a * x⁻¹ * a⁻¹,⟨?_,?_⟩,?_⟩
    · exact (laws L S).mul_mem (conj_in (mem_top x) ha)
        ((laws L S).inv_mem (letter_mem L q))
    · simp [x,a,z,MonoidHom.mem_ker]
    · simp [x,a,y,commutatorElement_def]
  have ex (i : L) : ∃ w : laws L S, ev y id w = y i ∧ ev z id w = 1 := by
    obtain ⟨w,hw,e⟩ := le i.2
    exact ⟨⟨w,hw.1⟩,e,hw.2⟩
  choose w k m using ex
  have eq : y = z := (Finite.injective_iff_surjective.mpr (quotient_surj t s f hf w))
    (funext fun i => by simp only [k i,m i,mul_inv_cancel,inv_one,mul_one]; rfl)
  exact bot_unique fun x hx => mem_bot.mpr (congrFun eq ⟨x,hx⟩)

/-- Proposition 2.5, for an arbitrary group with a complete central tower. -/
theorem nilpotent_image (t : Tower G) (s : Serial B) [Finite S]
    (f : B →* S) (hf : Function.Surjective f) : Group.IsNilpotent S := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (lowerCentralSeries S)
  have aux (k l : ℕ) (lt : k < l) (e : lowerCentralSeries S k = lowerCentralSeries S l) :
      ∃ n, lowerCentralSeries S n = ⊥ := by
    refine ⟨k,stable_term_trivial t s f hf _ ?_⟩
    change lowerCentralSeries S k ≤ lowerCentralSeries S (k+1)
    exact e.le.trans (lowerCentralSeries_antitone lt)
  exact nilpotent_iff_lowerCentralSeries.mpr ((lt_or_gt_of_ne ne).elim
    (fun h => aux i j h eq) (fun h => aux j i h eq.symm))

/-- Every element of the hull occurs as a coordinate of a finite system (4.1). -/
theorem in_system [Finite J] (a : J → G) {x : G} (hx : x ∈ hull (closure (Set.range a))) :
    ∃ (n : ℕ) (y : Fin n → G) (w : Fin n → laws (Fin n) J),
      (∀ i, y i = ev y a (w i)) ∧ x ∈ Set.range y := by
  obtain ⟨F,fg,hD,eq,hx⟩ := (hull_formula (fg_range a)).mp hx
  obtain ⟨s,hs,fs⟩ := (fg_iff F).mp fg
  let u := insert x s
  have hu : closure u = F := closure_eq_of_le _
    (Set.insert_subset hx ((closure_le _).mp hs.le)) (hs.ge.trans (closure_mono (Set.subset_insert _ _)))
  letI := (fs.insert x).fintype
  let e := (Fintype.equivFin u).symm
  let y := (Subtype.val : u → G) ∘ e
  have r : Set.range y = u := by
    unfold y
    rw [e.surjective.range_comp]
    exact Subtype.range_coe
  have h : (laws _ _).map (ev y a) = F := by
    rw [laws_map,r,hu,sup_eq_right.mpr hD,eq]
  have k (i) : ∃ w : laws (Fin (Fintype.card u)) J, y i = ev y a w := by
    have m : y i ∈ (laws _ _).map (ev y a) := by
      rw [h,← hu,← r]
      exact subset_closure (Set.mem_range_self i)
    obtain ⟨w,hw,ew⟩ := m
    exact ⟨⟨_,hw⟩,ew.symm⟩
  choose w hw using k
  exact ⟨_,y,w,hw,by rw [r]; exact Set.mem_insert _ _⟩

/-- The countability assertion of Theorem B follows already from contraction. -/
theorem countable_hull (t : Tower G) [Finite J] (a : J → G) :
    Countable (hull (closure (Set.range a))) := by
  classical
  let sol := fun (n : ℕ) (w : Fin n → laws (Fin n) J) => (t.solve a w).choose
  let U := fun n => ⋃ w, Set.range (sol n w)
  have c (n) : (U n).Countable := by
    haveI : Countable (Words (Fin n) J) := by
      unfold Words FreeGroup
      infer_instance
    exact Set.countable_iUnion (fun w => Set.countable_range (sol n w))
  apply Set.Countable.to_subtype
  apply (Set.countable_iUnion c).mono
  intro x hx
  obtain ⟨n,y,w,hy,hx⟩ := in_system a hx
  have he : y = sol n w := (t.solve a w).choose_spec.2 _ hy
  exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion.mpr ⟨w,he ▸ hx⟩⟩

end Chief741
