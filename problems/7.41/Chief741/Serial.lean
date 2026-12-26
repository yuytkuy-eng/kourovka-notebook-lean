import Chief741.Hull

namespace Chief741
open Subgroup
universe u
variable {G : Type u} [Group G] {A B D E F U V : Subgroup G}

/-- U and V are consecutive in C. -/
def Adjacent (C : Set (Subgroup G)) (U V : Subgroup G) : Prop :=
  U < V ∧ ∀ W ∈ C, U ≤ W → W ≤ V → W ≤ U ∨ V ≤ W

/-- A complete chain with normal jumps, as in the introduction.
The inequality on orbitSub is precisely invariance under conjugation by V. -/
structure Series (B : Subgroup G) (C : Set (Subgroup G)) : Prop where
  chain : IsChain (· ≤ ·) C
  start : B ∈ C
  first : ∀ U ∈ C, B ≤ U
  last : ⊤ ∈ C
  unions : ∀ S ⊆ C, S.Nonempty → sSup S ∈ C
  inters : ∀ S ⊆ C, S.Nonempty → sInf S ∈ C
  jumps : ∀ U ∈ C, ∀ V ∈ C, Adjacent C U V → orbitSub U V ≤ U

def Serial (B : Subgroup G) : Prop := ∃ C, Series B C

private theorem lt_of_le_not_ge_aux (h : A ≤ B) (k : ¬ B ≤ A) : A < B := ⟨h,k⟩

theorem Serial.localCriterion (s : Serial B) : Local B := by
  obtain ⟨C,h⟩ := s
  intro E fg le
  by_contra out
  let L := {X ∈ C | E ≤ X}
  let V := sInf L
  have vc : V ∈ C := h.inters L (fun _ t => t.1) ⟨⊤,h.last,le_top⟩
  have ev : E ≤ V := le_sInf fun _ t => t.2
  let K := {X ∈ C | X < V}
  have bk : B ∈ K := ⟨h.start,lt_of_le_not_ge_aux (h.first V vc) (fun t => out (ev.trans t))⟩
  have sub : K ⊆ C := fun _ t => t.1
  let U := sSup K
  have uc : U ∈ C := h.unions K sub ⟨_,bk⟩
  have eu : ¬ E ≤ U := by
    intro t
    obtain ⟨X,hX,k⟩ := fg_capture ⟨_,bk⟩ (h.chain.mono sub).directedOn fg t
    exact hX.2.2 (sInf_le (s := L) ⟨hX.1,k⟩)
  have adj : Adjacent C U V := by
    refine ⟨lt_of_le_not_ge_aux (sSup_le fun _ t => t.2.le) (fun t => eu (ev.trans t)), ?_⟩
    intro W hw _ wv
    by_cases t : V ≤ W
    · exact .inr t
    exact .inl (le_sSup (s := K) ⟨hw,lt_of_le_not_ge_aux wv t⟩)
  exact eu (le.trans ((orb_mono (h.first U uc) ev).trans (h.jumps U uc V vc adj)))

/-- A cover in the lattice of fixed points is a normal extension. -/
theorem local_cover (u : Local U) (v : Local V) (uv : U ≤ V)
    (gap : ∀ W, Local W → U ≤ W → W ≤ V → W ≤ U ∨ V ≤ W) : orbitSub U V ≤ U := by
  intro x hx
  let X := closure {x}
  have xX : x ∈ X := subset_closure (Set.mem_singleton _)
  have xo : X ≤ orbitSub U V := (closure_le _).mpr (Set.singleton_subset_iff.mpr hx)
  let D := U ⊔ X
  have d : D ≤ V := sup_le uv (xo.trans (orb_le uv le_rfl))
  have xd : x ∈ D := (show X ≤ D from le_sup_right) xX
  rcases gap (hull D) (local_hull _) (le_sup_left.trans le_hull) (hull_le d v) with l|r
  · exact l (le_hull xd)
  have sub : ∀ g ∈ V, ∀ b ∈ U, ∃ F ∈ blocks D, g * b * g⁻¹ ∈ orbitSub U F := by
    intro g hg b hb
    obtain ⟨F,hF,hg'⟩ := mem_hull.mp (r hg)
    exact ⟨_,hF,conj_in hg' hb⟩
  obtain ⟨F,hF,k⟩ := capture_orbit (blocks_ne D) (blocks_dir D) (orbitSub U)
    (fun _ _ t => orb_mono le_rfl t) sub (fg_one x) xo
  have j : F ⊔ X ∈ blocks D := sup_block hF (block_one xd)
  have a : D ≤ orbitSub U (F ⊔ X) := sup_le base_le (k.trans (orb_mono le_rfl le_sup_left))
  exact u _ j.1 (j.2.trans (orb_absorb a le_rfl)) ((show X ≤ F ⊔ X from le_sup_right) xX)

theorem Local.serial (l : Local B) : Serial B := by
  let S := {C : Set (Subgroup G) | IsChain (· ≤ ·) C ∧ ∀ X ∈ C, B ≤ X ∧ Local X}
  have z : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c cs ch
    refine ⟨⋃₀ c, ⟨?_,?_⟩,fun _ t => Set.subset_sUnion_of_mem t⟩
    · rintro X ⟨s,hs,hx⟩ Y ⟨t,ht,hy⟩ _
      rcases ch.total hs ht with h|h
      · exact (cs ht).1.total (h hx) hy
      · exact (cs hs).1.total hx (h hy)
    · rintro X ⟨s,hs,hx⟩
      exact (cs hs).2 X hx
  obtain ⟨C,⟨ch,good⟩,mx⟩ := zorn_subset S z
  have put (W : Subgroup G) (b : B ≤ W) (w : Local W)
      (k : ∀ X ∈ C, W ≤ X ∨ X ≤ W) : W ∈ C := by
    have hh : insert W C ∈ S := by
      refine ⟨ch.insert fun X hX _ => k X hX,?_⟩
      rintro X (rfl|hx)
      · exact ⟨b,w⟩
      · exact good X hx
    exact mx hh (Set.subset_insert _ _) (Set.mem_insert W C)
  refine ⟨C,ch,put B le_rfl l (fun X hX => .inl (good X hX).1),
    fun X hX => (good X hX).1, put ⊤ le_top local_normal (fun _ _ => .inr le_top),?_,?_,?_⟩
  · intro T tc ne
    obtain ⟨Y,hy⟩ := ne
    refine put _ ((good _ (tc hy)).1.trans (le_sSup hy))
      (local_sSup ⟨_,hy⟩ (ch.mono tc).directedOn fun _ t => (good _ (tc t)).2) ?_
    intro X hx
    by_cases h : X ≤ sSup T
    · exact .inr h
    exact .inl (sSup_le fun Z hz =>
      (ch.total (tc hz) hx).resolve_right fun a => h (a.trans (le_sSup hz)))
  · intro T tc _
    refine put _ (le_sInf fun _ t => (good _ (tc t)).1)
      (local_sInf fun _ t => (good _ (tc t)).2) ?_
    intro X hx
    by_cases h : sInf T ≤ X
    · exact .inl h
    exact .inr (le_sInf fun Z hz =>
      (ch.total hx (tc hz)).resolve_right fun a => h ((sInf_le hz).trans a))
  · intro U hu V hv adj
    refine local_cover (good _ hu).2 (good _ hv).2 adj.1.le ?_
    intro W hw uw wv
    refine adj.2 W (put W ((good _ hu).1.trans uw) hw ?_) uw wv
    intro X hx
    rcases ch.total hx hu with a|a
    · exact .inr (a.trans uw)
    rcases ch.total hv hx with b|b
    · exact .inl (wv.trans b)
    exact (adj.2 X hx a b).elim (fun t => .inr (t.trans uw)) (fun t => .inl (wv.trans t))

/-- Lemma 2.1. -/
theorem serial_iff : Serial B ↔ Local B := ⟨Serial.localCriterion,Local.serial⟩

theorem serial_hull (D : Subgroup G) : Serial (hull D) := (local_hull D).serial

theorem hull_min (h : D ≤ B) (s : Serial B) : hull D ≤ B := hull_le h s.localCriterion

/-- Lemma 2.2, union over the finitely generated normally generated overgroups. -/
theorem hull_formula (fg : D.FG) {x : G} :
    x ∈ hull D ↔ ∃ F : Subgroup G, F.FG ∧ D ≤ F ∧ orbitSub D F = F ∧ x ∈ F := by
  constructor
  · intro h
    obtain ⟨E,hE,hx⟩ := mem_hull.mp h
    exact ⟨D ⊔ E,fg_sup fg hE.1,le_sup_left,le_antisymm (orb_le le_sup_left le_rfl)
      (sup_le base_le (hE.2.trans (orb_mono le_rfl le_sup_right))), (le_sup_right : E ≤ D ⊔ E) hx⟩
  · rintro ⟨F,f,_,e,h⟩
    exact mem_hull.mpr ⟨F,⟨f,e.ge⟩,h⟩

end Chief741
