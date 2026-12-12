import Chief741.Open
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
namespace Chief741
open Subgroup Matrix

/-- The chief section A/B. The two subgroups are normal in the ambient group. -/
structure Chief {G : Type*} [Group G] (A B : Subgroup G) : Prop where
  upper_normal : A.Normal
  lower_normal : B.Normal
  proper : B < A
  gap : ∀ N : Subgroup G, N.Normal → B ≤ N → N ≤ A → N ≤ B ∨ A ≤ N

variable {p n : ℕ} [Fact p.Prime]

theorem chief_card {G : Type*} [Group G] {A B : Subgroup G} (h : Chief A B)
    {x : G} (hx : x ∈ A) (out : x ∉ B) (power : x ^ p ∈ B)
    (central : ∀ g : G, g * x * g⁻¹ * x⁻¹ ∈ B) : B.relindex A = p := by
  letI := h.upper_normal
  letI := h.lower_normal
  let f := QuotientGroup.mk' B
  have ker : f.ker = B := QuotientGroup.ker_mk' _
  have z : f x ∈ center (G ⧸ B) := by
    rw [mem_center_iff]
    intro u
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective B u
    have e : f (g * x * g⁻¹ * x⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr (central g)
    simp only [map_mul,map_inv,mul_inv_eq_one] at e
    change f g * f x = f x * f g
    exact mul_inv_eq_iff_eq_mul.mp e
  let C := zpowers (f x)
  haveI nc : C.Normal := by
    constructor
    intro a ha g
    rw [mem_center_iff.mp (zpowers_le.mpr z ha) g,mul_inv_cancel_right]
    exact ha
  have bn : B ≤ A ⊓ C.comap f := le_inf h.proper.le (by
    intro b hb
    rw [mem_comap,show f b = 1 from (QuotientGroup.eq_one_iff _).mpr hb]
    exact C.one_mem)
  have im : A.map f = C := by
    apply le_antisymm
    · apply map_le_iff_le_comap.mpr
      rcases h.gap _ (show (A ⊓ C.comap f).Normal by infer_instance) bn inf_le_left with l|r
      · exact (out (l (show x ∈ A ⊓ C.comap f from ⟨hx,mem_zpowers _⟩))).elim
      · exact r.trans inf_le_right
    · exact zpowers_le.mpr ⟨x,hx,rfl⟩
  have ne : f x ≠ 1 := fun e => out ((QuotientGroup.eq_one_iff x).mp e)
  have pow : f x ^ p = 1 := by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr power
  rw [← ker,relindex_ker,im,Nat.card_zpowers,orderOf_eq_prime pow ne]

variable {A B : Subgroup (P p n)}

theorem stable_image (h : A.Normal) : Stable n (A.map (P p n).subtype) := by
  rintro _ ⟨x,hx,rfl⟩ g hg
  exact ⟨_,h.conj_mem x hx ⟨g,hg⟩,rfl⟩

theorem image_mem {x : P p n} :
    x.val ∈ A.map (P p n).subtype ↔ x ∈ A := by
  change x ∈ (A.map (P p n).subtype).comap (P p n).subtype ↔ _
  rw [comap_map_eq_self_of_injective (P p n).subtype_injective]

/-- The congruence filtration inside Pₙ, with k = 0 at the top. -/
def level (p n k : ℕ) [Fact p.Prime] : Subgroup (P p n) :=
  ((red p (n+k)).comp (P p n).subtype).ker

instance level_normal (p n k : ℕ) [Fact p.Prime] : (level p n k).Normal :=
  by unfold level; infer_instance

theorem mem_level {x : P p n} {k : ℕ} : x ∈ level p n k ↔ x.val ∈ P p (n+k) := Iff.rfl

theorem chief_separated (hn : 1 ≤ n) (h : Chief A B) :
    ∃ k, A ⊓ level p n k ≤ B := by
  by_cases b : ∃ x ∈ B.map (P p n).subtype, ¬ scalar x
  · obtain ⟨k,_,hk⟩ := open_kernel hn (stable_image h.lower_normal) b
    exact ⟨k,fun x hx => image_mem.mp (hk (P_down (Nat.le_add_left k n) (mem_level.mp hx.2)))⟩
  push_neg at b
  by_cases a : ∃ x ∈ A.map (P p n).subtype, ¬ scalar x
  · obtain ⟨m,hm⟩ := upper_level hn (stable_image h.upper_normal) a
    let t := (p : ℤ_[p])^(n+m)
    have t0 : t ≠ 0 := pow_ne_zero _ (p_ne_zero p)
    have ta := hm t (pow_dvd_pow _ (Nat.le_add_left m n))
    let y : P p n := ⟨upper t,upper_mem (pow_dvd_pow _ (Nat.le_add_right n m))⟩
    have ya : y ∈ A := image_mem.mp ta
    have no : ¬ ∀ k, res p (n+k) t = 0 := by
      intro e
      apply t0
      apply PadicInt.ext_of_toZModPow.mp
      intro k
      apply (res_iff (k := k)).mpr
      exact (pow_dvd_pow _ (Nat.le_add_left k n)).trans (res_iff.mp
        ((e k).trans (map_zero (res p (n+k))).symm))
    obtain ⟨k,hk⟩ := not_forall.mp no
    let R := (red p (n+k)).comp (P p n).subtype
    let L := (B.map R).comap R
    letI := h.upper_normal
    letI := h.lower_normal
    haveI ln : L.Normal := by
      constructor
      intro w hw g
      obtain ⟨b',hb',e⟩ := (show R w ∈ B.map R from hw)
      refine ⟨_,h.lower_normal.conj_mem _ hb' g,?_⟩
      simp only [map_mul,map_inv,e]
    have bl : B ≤ L := le_comap_map _ _
    have al : ¬ A ≤ L := by
      intro l
      obtain ⟨u,hu,e⟩ := (show R y ∈ B.map R from l ya)
      have eq := red_iff.mp (show red p (n+k) u = red p (n+k) y from e) 0 1
      rw [(b _ (image_mem.mpr hu)).2.1,map_zero] at eq
      exact hk eq.symm
    have small : A ⊓ L ≤ B := (h.gap (A ⊓ L) (by infer_instance)
      (le_inf h.proper.le bl) inf_le_left).resolve_right fun e => al (e.trans inf_le_right)
    have sub : level p n k ≤ L := by
      intro u hu
      show R u ∈ B.map R
      rw [show R u = 1 from hu]
      exact (B.map R).one_mem
    exact ⟨k,(inf_le_inf_left A sub).trans small⟩
  · push_neg at a
    refine ⟨2,fun x hx => ?_⟩
    have eq : x.val = 1 := scalar_deep (a _ (image_mem.mpr hx.1))
      (P_down (Nat.le_add_left 2 n) (mem_level.mp hx.2))
    rw [show x = 1 from Subtype.ext eq]
    exact B.one_mem


private theorem pow_linear {R : Type*} [Ring R] (x : R) (h : (x-1)*(x-1) = 0) (r : ℕ) :
    x^r = 1 + r • (x-1) := by
  rw [mul_sub,mul_one,sub_eq_zero] at h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,ih,add_mul,one_mul,smul_mul_assoc,h,succ_nsmul]
    abel

theorem power_step {x : SL2 p} (hn : 1 ≤ n) (h : x ∈ P p n) : x^p ∈ P p (n+1) := by
  have h1 := P_down hn h
  let R := res p (n+1)
  let X := (red p (n+1) x).val
  have e : (X-1)*(X-1) = 0 := by
    have a := prod_zero h h1
    rw [map_mul,map_sub,map_one] at a
    exact a
  have kill : p • (X-1) = 0 := by
    ext i j
    rw [Matrix.smul_apply, Matrix.sub_apply,Matrix.zero_apply,nsmul_eq_mul]
    change (p : ZMod (p^(n+1))) * (R (x i j) - (1 : Matrix _ _ (ZMod (p^(n+1)))) i j) = 0
    have one : R ((1 : Mat p) i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod (p^(n+1)))) i j := by
      simp [one_apply,apply_ite R]
    rw [← one,← map_sub,← map_natCast R,← map_mul,← RingHom.mem_ker]
    unfold R res
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_succ']
    exact mul_dvd_mul dvd_rfl (mem_P.mp h i j)
  rw [P,MonoidHom.mem_ker,map_pow]
  apply Subtype.ext
  change ((red p (n+1) x ^ p : _) : Matrix (Fin 2) (Fin 2) (ZMod (p^(n+1)))) = 1
  rw [SpecialLinearGroup.coe_pow]
  exact (pow_linear X e p).trans (by rw [kill,add_zero])

/-- Theorem A(i). The order is the cardinality of the actual quotient A / B. -/
theorem theoremA_i (hn : 1 ≤ n) (h : Chief A B) :
    Nat.card (A ⧸ B.subgroupOf A) = p := by
  classical
  have ex := chief_separated hn h
  have pos : Nat.find ex ≠ 0 := by
    intro e
    have k := Nat.find_spec ex
    rw [e] at k
    exact h.proper.2 (fun x hx => k ⟨hx,mem_level.mpr x.2⟩)
  obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have next := Nat.find_spec ex
  rw [ek] at next
  have out := Nat.find_min ex (show k < Nat.find ex by omega)
  obtain ⟨x,hx,xb⟩ := Set.not_subset.mp out
  have xa : x ∈ A := hx.1
  have xl : x.val ∈ P p (n+k) := mem_level.mp hx.2
  apply chief_card h xa xb
  · exact next ⟨A.pow_mem xa _,mem_level.mpr (power_step (n := n+k) (by omega) xl)⟩
  · intro g
    refine next ⟨A.mul_mem (h.upper_normal.conj_mem _ xa g) (A.inv_mem xa),mem_level.mpr ?_⟩
    change red p (n+k+1) (g.val * x.val * g.val⁻¹ * x.val⁻¹) = 1
    have e := (commute_red xl (P_down hn g.property)).symm.eq
    rw [map_mul,map_mul,map_mul,map_inv,map_inv,e,mul_inv_cancel_right,mul_inv_cancel]

end Chief741
