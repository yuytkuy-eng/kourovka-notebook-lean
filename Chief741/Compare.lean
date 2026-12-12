import Chief741.Ray

noncomputable section
namespace Chief741
open Filter
open scoped Topology
set_option maxHeartbeats 800000
variable {B E K J ι L : Type*} [CommRing B] [Field E] [Field K] [Field L]
  {p : ℕ} [Fact p.Prime]

theorem fraction_extension (φ : B →+* E) (g : B →+* L)
    (gen : ∀ x : E, ∃ b c : B, x = φ b / φ c) (eq : RingHom.ker φ = RingHom.ker g) :
    ∃ f : E →+* L, ∀ b, f (φ b) = g b := by
  let R := B ⧸ RingHom.ker φ
  letI : Algebra R E := φ.kerLift.toAlgebra
  haveI : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr φ.kerLift_injective
  haveI : IsFractionRing R E := IsFractionRing.of_field _ _ fun x => by
    obtain ⟨b,c,h⟩ := gen x
    exact ⟨Ideal.Quotient.mk _ b,Ideal.Quotient.mk _ c,h⟩
  let f : R →+* L := Ideal.Quotient.lift _ g fun a ha => RingHom.mem_ker.mp (eq ▸ ha)
  have inj : Function.Injective f := by
    intro x y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    intro e
    apply sub_eq_zero.mp
    rw [← map_sub,Ideal.Quotient.eq_zero_iff_mem,eq,RingHom.mem_ker,map_sub]
    exact sub_eq_zero.mpr e
  exact ⟨IsFractionRing.lift inj,fun b => IsFractionRing.lift_algebraMap inj (Ideal.Quotient.mk _ b)⟩

theorem range_fractions (φ : B →+* E) {x : E} (hx : x ∈ Subfield.closure (Set.range φ)) :
    ∃ b c : B, x = φ b / φ c := by
  obtain ⟨b,hb,c,hc,rfl⟩ := Subfield.mem_closure_iff.mp hx
  have sub : Subring.closure (Set.range φ) ≤ φ.range := Subring.closure_le.mpr fun _ h => h
  obtain ⟨b,rfl⟩ := sub hb
  obtain ⟨c,rfl⟩ := sub hc
  exact ⟨_,_,rfl⟩

/-- Factor an evaluation which lands in the image of a field embedding. -/
theorem factor_ring (π : B →+* L) (a : E →+* L) (inE : ∀ b, π b ∈ a.range) :
    ∃ φ : B →+* E, ∀ b, a (φ b) = π b := by
  choose f e using fun b => RingHom.mem_range.mp (inE b)
  exact ⟨{ toFun := f
           map_one' := a.injective (by rw [e,map_one,map_one])
           map_zero' := a.injective (by rw [e,map_zero,map_zero])
           map_mul' := fun x y => a.injective (by rw [e,map_mul,map_mul,e,e])
           map_add' := fun x y => a.injective (by rw [e,map_add,map_add,e,e]) },e⟩

/-- An integral family of points, specializing at the first component into
the p-adic integers, and in the other components along a real ray. -/
abbrev Both (p : ℕ) [Fact p.Prime] (ι : Type*) := ℤ_[p] × (ι → ℝ)
abbrev pad (p : ℕ) [Fact p.Prime] (ι : Type*) : Both p ι →+* ℤ_[p] :=
  RingHom.fst _ _
abbrev atReal (p : ℕ) [Fact p.Prime] {ι : Type*} (i : ι) : Both p ι →+* ℝ :=
  (Pi.evalRingHom (fun _ => ℝ) i).comp (RingHom.snd _ _)

theorem Pointed.compare {t : J → B} (s : Pointed t)
    (f : B →+* Both p ι) (a : E →+* ℚ_[p]) (φ : B →+* E)
    (comm : ∀ b, a (φ b) = (f b).1)
    (gen : ∀ x : E, ∃ b c : B, x = φ b / φ c)
    (gp : AlgebraicIndependent ℤ (φ ∘ t))
    {l : Filter ι} [l.NeBot] (h : Both p ι) (v : J → Both p ι)
    (par : ∀ j, f (t j) = h * v j) (prime : h.1 = p)
    (hz : Tendsto h.2 l (𝓝 0)) (hn : ∀ᶠ i in l, h.2 i ≠ 0)
    {u : J → ℝ} (gu : AlgebraicIndependent ℤ u)
    (vu : ∀ j, Tendsto (v j).2 l (𝓝 (u j)))
    (lim : ∀ b, Pointed.HasLimit (atReal p) l (f b))
    (real : ∀ᶠ i in l, AlgebraicIndependent ℤ (fun j => (f (t j)).2 i)) :
    (∀ b ∈ Ideal.span (Set.range t), φ b ≠ 1) ∧
    ∀ᶠ i in l, ∃ σ : E →+* ℝ, ∀ b, σ (φ b) = (f b).2 i := by
  let π := (pad p ι).comp f
  have sub : Ideal.span (Set.range t) ≤ RingHom.ker ((res p 1).comp π) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change res p 1 (f (t j)).1 = 0
    rw [← RingHom.mem_ker,res,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one,par,
      Prod.fst_mul,prime]
    exact dvd_mul_right _ _
  have small (b) (hb : b ∈ Ideal.span (Set.range t)) : φ b ≠ 1 := by
    intro e
    have one : (f b).1 = 1 := Subtype.ext
      ((comm b).symm.trans ((congrArg a e).trans ((map_one a).trans (PadicInt.coe_one).symm)))
    have k : res p 1 (f b).1 = 0 := sub hb
    rw [one,← RingHom.mem_ker,res,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one] at k
    have q := (PadicInt.norm_lt_one_iff_dvd _).mpr k
    simp at q
  have sm (b) (hb : b ∈ Ideal.span (Set.range t)) : b-1 ∉ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub,map_one,sub_eq_zero]
    exact small b hb
  refine ⟨small,?_⟩
  let e (i : ι) := (atReal p i).comp f
  have nz (b) (hb : φ b ≠ 0) : ∀ᶠ i in l, e i b ≠ 0 := by
    apply s.ray_nonzero f (pad p ι) (atReal p) h v par prime hz hn gu vu lim b
    intro he
    apply hb
    apply a.injective
    rw [comm,map_zero,show (f b).1 = 0 from he]
    rfl
  filter_upwards [s.eventually_ker φ gp sm e nz,real] with i le hi
  haveI := RingHom.ker_isPrime φ
  exact fraction_extension φ (e i) gen (le_antisymm le (s.rigid_generic (e i) hi _ sm le))

end Chief741
