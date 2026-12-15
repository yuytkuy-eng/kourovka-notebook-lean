import Protasov.Classification

/-!
# Kourovka Problem 21.107 on countable groups

The obstruction via a free ultrafilter is also used for the countable Boolean
group in gpt-6-astra, M. Kinyon and J. Urban, Results on problems from the
Kourovka Notebook, v4, §3.44. The two constructions in this project cover all
countably infinite abelian groups and all countable topologizable groups.
-/

open Set Filter
namespace Protasov

/-- Every point-finite sequence misses some open neighbourhood of zero
at arbitrarily late indices. -/
theorem Levels.missed_open {G : Type*} [AddCommGroup G] (L : Levels G)
    [t : TopologicalSpace G] (ht : t = L.topology)
    (F : ℕ → Set G) (hf : ∀ n, (F n).Finite) (hp : PointFinite F) :
    ∃ U : Set G, IsOpen U ∧ 0 ∈ U ∧ ∀ m : ℕ, ∃ n > m, F n ∩ U = ∅ := by
  let r := fun x : G => L.height x - 1
  have hr : ∀ m, {x | r x ≤ m}.Finite := by
    intro m
    apply (L.finite_initial (m+1)).subset
    intro x hx
    change L.height x - 1 ≤ m at hx
    change L.height x ≤ m+1
    omega
  have hu : ∀ A, ∀ x ∈ L.ball A 0, 0 < r x → r x ∈ A := by
    intro A x hx hpos
    refine L.index_mem hx ?_
    intro he
    have h0 := L.height_le.mpr (L.zero_mem 0)
    change 0 < L.height x - 1 at hpos
    rw [he] at hpos
    omega
  obtain ⟨A, hA, hmiss⟩ := missed r hr (fun A => L.ball A 0) hu hf hp
  exact ⟨_, L.open_ball ht hA 0, L.zero_ball A 0, hmiss⟩

/-- The stronger theorem, for each choice of the abstract group G. -/
theorem every_countable_abelian (G : Type*) [AddCommGroup G] [Countable G] [Infinite G] :
    ∃ _ : TopologicalSpace G, IsTopologicalAddGroup G ∧ T2Space G ∧
      (∃ D : ℕ → Set G, (∀ i, Dense (D i) ∧ (D i).Nonempty) ∧
        (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = univ) ∧
      ∀ F : ℕ → Set G, (∀ n, (F n).Finite) → PointFinite F →
        ∃ U : Set G, IsOpen U ∧ 0 ∈ U ∧ ∀ m : ℕ, ∃ n > m, F n ∩ U = ∅ := by
  obtain ⟨L⟩ := levels_exist G
  letI := L.topology
  refine ⟨L.topology, L.topologicalGroup rfl, L.hausdorff rfl,
    ⟨L.piece, ?_, L.piece_disjoint, L.piece_cover⟩, L.missed_open rfl⟩
  intro i
  exact ⟨L.dense_piece rfl i, (L.dense_piece rfl i).nonempty⟩

/-- Even the additive group of integers admits a counterexample topology. -/
theorem integer_counterexample :
    ∃ _ : TopologicalSpace ℤ, IsTopologicalAddGroup ℤ ∧ T2Space ℤ ∧
      (∃ D : ℕ → Set ℤ, (∀ i, Dense (D i) ∧ (D i).Nonempty) ∧
        (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = univ) ∧
      ¬ ∃ F : ℕ → Set ℤ, Expansive F := by
  obtain ⟨t, hg, ht, hd, hn⟩ := every_countable_abelian ℤ
  refine ⟨t, hg, ht, hd, ?_⟩
  rintro ⟨F, hf, hdis, hh⟩
  obtain ⟨U, hU, h0, hmiss⟩ := hn F hf (pointFinite_of_disjoint hdis)
  obtain ⟨m, hm⟩ := hh U hU ⟨0, h0⟩
  obtain ⟨n, hn', he⟩ := hmiss m
  exact (hm n hn').ne_empty he

/-- The negative answer to Protasov's question, without hypotheses. -/
theorem kourovka_21_107 :
    ∃ (X : Type) (_ : AddCommGroup X) (_ : TopologicalSpace X),
      Countable X ∧ Infinite X ∧ IsTopologicalAddGroup X ∧ T2Space X ∧
      (∃ D : ℕ → Set X, (∀ i, Dense (D i) ∧ (D i).Nonempty) ∧
        (Pairwise fun i j => Disjoint (D i) (D j)) ∧ (⋃ i, D i) = univ) ∧
      ¬ ∃ F : ℕ → Set X, Expansive F := by
  obtain ⟨t, hg, ht, hd, hn⟩ := integer_counterexample
  exact ⟨ℤ, inferInstance, t, inferInstance, inferInstance, hg, ht, hd, hn⟩

end Protasov
