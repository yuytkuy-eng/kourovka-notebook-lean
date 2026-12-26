import Chief741.Rigidity
import Chief741.Padic

/-!
Instead of evaluating a multivariate formal solution, compare both specializations
in one ring. In the p-adic component h = p. On the real side h tends to zero
through nonzero values, and t/h tends to an algebraically independent vector.
-/
noncomputable section
namespace Chief741.Pointed
open Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {B C J ι : Type*} [CommRing B] [CommRing C] {t : J → B} {l : Filter ι}
  {p : ℕ} [Fact p.Prime]

def HasLimit (e : ι → C →+* ℝ) (l : Filter ι) (x : C) :=
  ∃ r : ℝ, Tendsto (fun i => e i x) l (𝓝 r)

theorem limit_adjoin (e : ι → C →+* ℝ) {s : Set C}
    (h : ∀ x ∈ s, HasLimit e l x) {x : C} (hx : x ∈ Algebra.adjoin ℤ s) : HasLimit e l x := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap n => exact ⟨n,by simpa using (tendsto_const_nhds (f := l) (x := (n : ℝ)))⟩
  | add _ _ _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    exact ⟨_,by simp only [map_add]; exact ha.add hb⟩
  | mul _ _ _ _ a b =>
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    exact ⟨_,by simp only [map_mul]; exact ha.mul hb⟩

theorem ray_nonzero (s : Pointed t) (f : B →+* C)
    (π : C →+* ℤ_[p]) (e : ι → C →+* ℝ) (h : C) (v : J → C)
    (par : ∀ j, f (t j) = h * v j) (prime : π h = p)
    (hz : Tendsto (fun i => e i h) l (𝓝 0)) (hn : ∀ᶠ i in l, e i h ≠ 0)
    {u : J → ℝ} (gu : AlgebraicIndependent ℤ u)
    (vu : ∀ j, Tendsto (fun i => e i (v j)) l (𝓝 (u j)))
    (lim : ∀ b, HasLimit e l (f b))
    (b : B) (ne : π (f b) ≠ 0) : ∀ᶠ i in l, e i (f b) ≠ 0 := by
  let S := Algebra.adjoin ℤ (Set.range f ∪ Set.range v ∪ {h})
  have vf (b) : f b ∈ S := Algebra.subset_adjoin (.inl (.inl ⟨b,rfl⟩))
  have vv (j) : v j ∈ S := Algebra.subset_adjoin (.inl (.inr ⟨j,rfl⟩))
  have vh : h ∈ S := Algebra.subset_adjoin (.inr rfl)
  have allLim (x) (hx : x ∈ S) : HasLimit e l x := by
    refine limit_adjoin e ?_ hx
    rintro _ ((⟨y,rfl⟩ | ⟨j,rfl⟩) | rfl)
    · exact lim _
    · exact ⟨_,vu j⟩
    · exact ⟨_,hz⟩
  have div {z} (hZ : z ∈ Ideal.span (Set.range t)) :
      ∃ y : C, y ∈ S ∧ f z = h*y := by
    induction hZ using Submodule.span_induction with
    | mem x hx => obtain ⟨j,rfl⟩ := hx; exact ⟨_,vv j,par j⟩
    | zero => exact ⟨0,S.zero_mem,by simp⟩
    | add _ _ _ _ a c =>
      obtain ⟨y,hy,ey⟩ := a
      obtain ⟨z,hz,ez⟩ := c
      exact ⟨_,S.add_mem hy hz,by rw [map_add,ey,ez,mul_add]⟩
    | smul a _ _ ih =>
      obtain ⟨y,hy,ey⟩ := ih
      exact ⟨_,S.mul_mem (vf a) hy,by rw [smul_eq_mul,map_mul,ey]; ring⟩
  have approx {x} (hx : x ∈ S) : ∃ q : MvPolynomial J ℤ, ∃ y ∈ S,
      x = MvPolynomial.aeval v q + h*y ∧
      Tendsto (fun i => e i x) l (𝓝 (MvPolynomial.aeval u q)) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨z,rfl⟩ | ⟨j,rfl⟩) | rfl
      · obtain ⟨n,a⟩ := s.residue z
        obtain ⟨y,hy,ey⟩ := div a
        rw [map_sub,map_intCast] at ey
        have eq : f z = n + h*y := by rw [← ey]; ring
        refine ⟨MvPolynomial.C n,y,hy,by simpa using eq,?_⟩
        obtain ⟨r,hr⟩ := allLim y hy
        rw [eq]
        simpa using (tendsto_const_nhds (x := (n : ℝ))).add (hz.mul hr)
      · exact ⟨MvPolynomial.X j,0,S.zero_mem,by simp,by simpa using vu j⟩
      · exact ⟨0,1,S.one_mem,by simp,by simpa using hz⟩
    | algebraMap z =>
      exact ⟨MvPolynomial.C z,0,S.zero_mem,by simp,by simp; exact tendsto_const_nhds⟩
    | add x z _ _ a c =>
      obtain ⟨q,y,hy,ey,ly⟩ := a
      obtain ⟨r,w,hw,ew,lw⟩ := c
      exact ⟨q+r,_,S.add_mem hy hw,by rw [map_add,ey,ew]; ring,by simpa using ly.add lw⟩
    | mul x z hx hz a c =>
      obtain ⟨q,y,hy,ey,ly⟩ := a
      obtain ⟨r,w,hw,ew,lw⟩ := c
      have m : MvPolynomial.aeval v q ∈ S := by
        rw [show MvPolynomial.aeval v q = x - h*y by rw [ey,add_sub_cancel_right]]
        exact S.sub_mem hx (S.mul_mem vh hy)
      exact ⟨q*r,_,S.add_mem (S.mul_mem hy hz) (S.mul_mem m hw),
        by rw [map_mul,ey,ew]; ring,by simpa using ly.mul lw⟩
  have deep (k : ℕ) (x : C) (hx : x ∈ S) (bad : ¬ ∀ᶠ i in l, e i x ≠ 0) :
      (p : ℤ_[p])^k ∣ π x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      obtain ⟨q,y,hy,ey,ly⟩ := approx hx
      have eq : MvPolynomial.aeval u q = 0 := by_contra fun a => bad (ly.eventually_ne a)
      have eq' : q = 0 := gu (eq.trans (map_zero _).symm)
      rw [eq',map_zero,zero_add] at ey
      rw [ey,map_mul,prime,pow_succ']
      exact mul_dvd_mul_left _ (ih y hy (fun a => bad ((hn.and a).mono fun i hi => by
        rw [ey,map_mul]; exact mul_ne_zero hi.1 hi.2)))
  by_contra bad
  apply ne
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  apply res_iff.mpr
  rw [sub_zero]
  exact deep k _ (vf b) bad

end Chief741.Pointed
