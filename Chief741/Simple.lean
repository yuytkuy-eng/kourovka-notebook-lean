import Chief741.Finite

namespace Chief741
open Subgroup
universe u v
variable {G : Type u} [Group G] {S : Type v} [Group S] {B D : Subgroup G}

def AbsolutelySimple (G : Type*) [Group G] : Prop :=
  Nontrivial G ∧ ∀ B : Subgroup G, Serial B → B = ⊥ ∨ B = ⊤

/-- A serial subgroup of a serial subgroup is serial in the ambient group. -/
theorem Serial.trans (h : Serial B) {A : Subgroup B} (a : Serial A) :
    Serial (A.map B.subtype) := by
  rw [serial_iff]
  intro E fg k
  have eb : E ≤ B := h.localCriterion E fg (k.trans (orb_mono (map_subtype_le A) le_rfl))
  let E' := E.subgroupOf B
  have eq : E'.map B.subtype = E := map_subgroupOf_eq_of_le eb
  have fe : E'.FG := by
    obtain ⟨s,e,hs⟩ := (fg_iff E).mp fg
    have sb : s ⊆ (B : Set G) := (closure_le _).mp (e.le.trans eb)
    refine (fg_iff _).mpr ⟨B.subtype ⁻¹' s,?_,hs.preimage B.subtype_injective.injOn⟩
    apply map_injective B.subtype_injective
    rw [MonoidHom.map_closure,Set.image_preimage_eq_of_subset ?_,eq,e]
    rwa [show Set.range B.subtype = (B : Set G) from Subtype.range_coe]
  have co : E' ≤ orbitSub A E' := by
    have hh : E'.map B.subtype ≤ (orbitSub A E').map B.subtype := by
      rw [map_orbit,eq]
      exact k
    have m := map_le_iff_le_comap.mp hh
    rwa [comap_map_eq_self_of_injective B.subtype_injective] at m
  exact eq.ge.trans (map_mono (a.localCriterion _ fe co))

/-- Lemma 2.2, internal assertion. -/
theorem hull_inside (D : Subgroup G) : hull (D.subgroupOf (hull D)) = ⊤ := by
  let T := hull D
  let H := hull (D.subgroupOf T)
  have a : T ≤ H.map T.subtype := hull_min
    ((map_subgroupOf_eq_of_le (show D ≤ T from le_hull)).ge.trans (map_mono le_hull))
    ((serial_hull D).trans (serial_hull _))
  have b : (⊤ : Subgroup T).map T.subtype ≤ H.map T.subtype :=
    (map_subtype_le _).trans a
  have k := map_le_iff_le_comap.mp b
  rw [comap_map_eq_self_of_injective T.subtype_injective] at k
  exact top_unique k

theorem hull_inside_fg (h : D.FG) : (D.subgroupOf (hull D)).FG := by
  let T := hull D
  obtain ⟨s,e,hs⟩ := (fg_iff D).mp h
  have sb : s ⊆ (T : Set G) := (closure_le _).mp (e.le.trans le_hull)
  refine (fg_iff _).mpr ⟨T.subtype ⁻¹' s,?_,hs.preimage T.subtype_injective.injOn⟩
  apply map_injective T.subtype_injective
  rw [MonoidHom.map_closure,Set.image_preimage_eq_of_subset ?_,e,
    map_subgroupOf_eq_of_le (show D ≤ T from le_hull)]
  rwa [show Set.range T.subtype = (T : Set G) from Subtype.range_coe]

theorem force_top (h : hull D = ⊤) (k : D ≤ B) (b : Local B) : B = ⊤ :=
  top_unique (h.ge.trans (hull_le k b))

theorem maximal_local (fg : D.FG) (gen : hull D = ⊤)
    {K : Subgroup G} (kn : K.Normal) (kp : K ≠ ⊤) :
    ∃ M : Subgroup G, K ≤ M ∧ M.Normal ∧ M ≠ ⊤ ∧
      ∀ U : Subgroup G, Local U → M ≤ U → U ≤ M ∨ U = ⊤ := by
  let F := {M : Subgroup G | Local M ∧ M ≠ ⊤}
  have a : ∀ C ⊆ F, IsChain (· ≤ ·) C → ∀ U ∈ C, ∃ V ∈ F, ∀ W ∈ C, W ≤ V := by
    intro C sub ch U hu
    have ne : C.Nonempty := ⟨U,hu⟩
    refine ⟨sSup C,⟨local_sSup ne ch.directedOn fun _ t => (sub t).1,?_⟩,fun _ t => le_sSup t⟩
    intro top
    obtain ⟨W,hW,dw⟩ := fg_capture ne ch.directedOn fg (show D ≤ sSup C by rw [top]; exact le_top)
    exact (sub hW).2 (force_top gen dw (sub hW).1)
  obtain ⟨M,km,⟨ml,mp⟩,mx⟩ := zorn_le_nonempty₀ F a K ⟨local_normal,kp⟩
  have gap (U : Subgroup G) (lu : Local U) (mu : M ≤ U) : U ≤ M ∨ U = ⊤ := by
    by_cases e : U = ⊤
    · exact .inr e
    · exact .inl (mx ⟨lu,e⟩ mu)
  have n : M.Normal := by
    have o := local_cover ml (local_normal (B := ⊤)) le_top (fun W l m _ =>
      (gap W l m).imp_right Eq.ge)
    exact ⟨fun x hx g => o (conj_in (mem_top g) hx)⟩
  exact ⟨M,km,n,mp,gap⟩

/-- Lemma 2.3, with perfection expressed using the ambient subgroup commutator. -/
theorem simple_quotient (fg : D.FG) (gen : hull D = ⊤)
    (f : G →* S) (nontriv : D.map f ≠ ⊥) (perfect : D.map f ≤ ⁅D.map f,D.map f⁆) :
    ∃ M : Subgroup G, ∃ _ : M.Normal,
      AbsolutelySimple (G ⧸ M) ∧ commutator (G ⧸ M) = ⊤ := by
  have proper : f.ker ≠ ⊤ := fun e => nontriv ((Subgroup.map_eq_bot_iff D).mpr (le_top.trans e.ge))
  obtain ⟨M,km,mn,mp,gap⟩ := maximal_local fg gen (MonoidHom.normal_ker f) proper
  let q := QuotientGroup.mk' M
  have qk : q.ker = M := QuotientGroup.ker_mk' _
  have qs := QuotientGroup.mk'_surjective M
  refine ⟨M,mn,⟨?_,?_⟩,?_⟩
  · by_contra! bad
    exact mp (QuotientGroup.subgroup_eq_top_of_subsingleton M (not_nontrivial_iff_subsingleton.mp bad))
  · intro U su
    have ku : M ≤ U.comap q := qk.ge.trans (by
      intro x hx
      rw [mem_comap,MonoidHom.mem_ker.mp hx]
      exact U.one_mem)
    rcases gap _ (su.localCriterion.comap q) ku with h|h
    · left
      apply comap_injective qs
      rw [MonoidHom.comap_bot,qk]
      exact le_antisymm h ku
    · right
      apply comap_injective qs
      rw [comap_top]
      exact h
  · have df : D ≤ (commutator G) ⊔ f.ker := by
      rw [← comap_map_eq,← map_le_iff_le_comap, map_commutator_eq]
      have k : D.map f ≤ f.range := fun _ ⟨x,_,e⟩ => ⟨x,e⟩
      exact perfect.trans (commutator_mono k k)
    have d : D ≤ (commutator (G ⧸ M)).comap q := by
      refine df.trans (sup_le (map_le_iff_le_comap.mp ?_) (km.trans ?_))
      · rw [map_commutator_eq, MonoidHom.range_eq_top_of_surjective q qs]
        exact le_rfl
      · intro x hx
        rw [mem_comap,MonoidHom.mem_ker.mp (qk.ge hx)]
        exact (commutator _).one_mem
    apply comap_injective qs
    rw [comap_top]
    exact force_top gen d local_normal

theorem nonabelian_perfect {Q : Type*} [Group Q] [Nontrivial Q]
    (h : commutator Q = ⊤) : ∃ x y : Q, x*y ≠ y*x := by
  by_contra! ab
  have zero : commutator Q ≤ ⊥ := by
    apply commutator_le.mpr
    intro a _ b _
    rw [mem_bot,commutatorElement_def,ab a b,mul_inv_cancel_right,mul_inv_cancel]
  exact top_ne_bot (le_bot_iff.mp (h.ge.trans zero))

end Chief741
