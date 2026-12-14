module

public import MAKH.QuotientRound

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic Bundle Module Filter Topology Set
open scoped Manifold ContDiff ComplexOrder MatrixOrder
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
open Manifold TauCeti.Manifold MAKH.GeoPath
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M]
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

open MeasureTheory

/-- Both optimal-quotient arguments for smooth solutions, obtaining the
uniform Hölder bound first and using this bound for the Dini comparison.
The common initial modulus of the potentials is derived from Lemma 2.1. -/
theorem quotient_estimates [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (j p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (A : ℝ) :
    (∃ H : ℝ, 0 < H ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      ∀ x y, |φ x - φ y| ≤ H * √(dist x y)) ∧
    (DiniAt Ω R 1 → ∃ G : ℝ, 0 < G ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∀ x y, |φ x - φ y| ≤ G * dist x y) ∧
        ∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) := by
  have : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I₀ p) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
  obtain ⟨K,hK,hround⟩ := quotient_round hd hj hw hg (⟨0,hn⟩ : Fin n)
  obtain ⟨C,_,hc⟩ := potential_bounds hd hj hw hχ A
  obtain ⟨B,hB,hf⟩ := density_modulus hd hj hw hχ
  obtain ⟨η,hηn,_,_,hη,ho⟩ := Abp.lemma_2_1 hd hj hw hχ A
  have hΩn : ∀ᶠ r in 𝓝[>] 0, 0 ≤ Ω r := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr using hΩ₀ _ ⟨hr.1,hr.2.le⟩
  have hη' : ∀ᶠ r in 𝓝[>] 0, 0 ≤ η r := Eventually.of_forall hηn
  have hZ (r) (hr : r ∈ Ioo 0 R) : 0 ≤ densityError Ω B r :=
    add_nonneg (hΩ₀ _ ⟨hr.1,hr.2.le⟩) (mul_nonneg hB hr.1.le)
  have prepare (φ F : M → ℝ) (b : ℝ) (hs : solution n hw hχ φ F b)
      (hmod : IsDataModulus F Ω R) :
      ∃ f : M → ℝ, HasDensity hw n φ f ∧
      ∀ x y, dist x y < R → Real.log (f x) - Real.log (f y) ≤ densityError Ω B (dist x y) := by
    obtain ⟨f,hvol,he⟩ := hf φ F b hs
    exact ⟨f,hvol,fun x y hxy =>
      (le_abs_self _).trans (he Ω R hmod.2.2.2.2.2.2 x y hxy.le)⟩
  have hlo (r) (hr : r ∈ Ioo 0 R) : 1*r ≤ √r := by
    rw [one_mul]
    exact (Real.le_sqrt hr.1.le hr.1.le).mpr
      (show r^2 ≤ r by nlinarith only [hr.1,hr.2.le.trans hR'])
  have hsm := sqrt_small n (2*K+2) (upper_pos hK C).le hB hΩ hη hΩn hη'
  obtain ⟨H,hH,hrnd⟩ := hround hR hR zero_lt_one
    (show MonotoneOn Real.sqrt (Ici 0) from fun _ _ _ _ h => Real.sqrt_le_sqrt h)
    (fun _ h => Real.sqrt_pos.mpr h) Real.sqrt_zero (fun _ _ => rfl)
    hlo (fun _ h => Real.contDiffAt_sqrt h.1.ne') hZ hsm
  have hh (φ F : M → ℝ) (b : ℝ) (hs : solution n hw hχ φ F b)
      (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (hF : ∀ x, |F x| ≤ A) (hmod : IsDataModulus F Ω R) :
      ∀ x y, |φ x - φ y| ≤ H * √(dist x y) := by
    by_cases hnc : ∃ x y, φ x ≠ φ y
    · have hW : ContMDiff I₀ 𝓘(ℝ) ∞ (weight K φ) := (Φ_smooth K).exp.contMDiff.comp hφ
      obtain ⟨hL,hmax,_⟩ := sqrt_maximum hφ hW (fun _ => Real.exp_pos _) hnc
      obtain ⟨f,hvol,hlog⟩ := prepare φ F b hs hmod
      have hpot (x y : M) (_ : dist x y < R) : φ y-φ x ≤ η (dist x y) := by
        rw [dist_comm]
        exact (le_abs_self _).trans (ho φ F b hs hF y x)
      exact (hrnd hs hvol (hc φ F b hs hF) hlog hpot hL hmax).2
    · push Not at hnc
      intro x y
      rw [hnc x y,sub_self,abs_zero]
      positivity
  refine ⟨⟨H,hH,hh⟩,?_⟩
  intro hi
  obtain ⟨hm',hl,hi'⟩ := (scale_inputs hR hm hΩ₀).1 hi
  obtain ⟨θ,hθ,hθm,hθp,hθi,hθo,_,⟨c,hc',hgain⟩,_⟩ := scale_lemma hR hm' hl hi'
  have hsm' := dini_small n (show 0 ≤ 2*K+2 by positivity) (upper_pos hK C).le
    hB hH.le hΩ hΩn (half_pos hR) (hθ.differentiableOn (by simp)) hθm hθp hθi hθo
  have ht := dini_limit_zero (half_pos hR) (hθm.monotoneOn _) (fun t h => (hθp t h.1).le) hθi
  obtain ⟨δ,hδ,hgood⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht.eventually (gt_mem_nhds zero_lt_one))
  let S := min δ (R/2)
  have hS : 0 < S := lt_min hδ (half_pos hR)
  have hsi := hθi.mono_set (Ioc_subset_Ioc (le_refl 0) (min_le_right δ (R/2)))
  obtain ⟨hcont,hmono,hzero,hpos,he⟩ := cutoff_gauge hS hθ.continuousOn hsi
    (fun _ hr => (hgood ⟨hr.1,hr.2.trans_le (min_le_left _ _)⟩).le)
  obtain ⟨_,_,d,D,hd',hD,hbounds⟩ := gauge_bounds hS hsi
  obtain ⟨L,hL,hsec⟩ := hround hR hS hd' hmono hpos hzero he
    (fun r h => (hbounds r ⟨h.1.le,h.2.le⟩).1.trans_eq (he _ h).symm)
    (fun _ hr => ((gauge_smooth hθ hsi).contDiffAt (Ioo_mem_nhds hr.1 hr.2)).of_le (by simp))
    hZ hsm'
  obtain ⟨G,_,hgrad⟩ := gradient_from_lipschitz (M:=M) (E:=E)
  have h₀ := mul_pos hL hD
  refine ⟨max (L*D) (L*D*G),lt_max_of_lt_left h₀,?_⟩
  intro φ F b hs hφ hF hmod
  have hLip (x y : M) : |φ x-φ y| ≤ L*D*dist x y := by
    by_cases hnc : ∃ u v, φ u ≠ φ v
    · have hW : ContMDiff I₀ 𝓘(ℝ) ∞ (weight K φ) := (Φ_smooth K).exp.contMDiff.comp hφ
      obtain ⟨hl',hmax,_⟩ := gauge_maximum hφ hW (fun _ => Real.exp_pos _) hnc hS hc'
        hsi hgain (hcont.mono Ioi_subset_Ici_self) hpos he
      obtain ⟨f,hvol,hlog⟩ := prepare φ F b hs hmod
      have hpot (u v : M) (_ : dist u v < R) : φ v - φ u ≤ normHalf H (dist u v) :=
        (le_abs_self _).trans (by simpa only [normHalf,dist_comm v u] using hh φ F b hs hφ hF hmod v u)
      refine ((hsec hs hvol (hc φ F b hs hF) hlog hpot hl' hmax).2 x y).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((hbounds _ ⟨le_min dist_nonneg hS.le,min_le_right _ _⟩).2.trans
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hD.le)) hL.le
    · push Not at hnc
      rw [hnc x y,sub_self,abs_zero]
      positivity
  exact ⟨fun x y => (hLip x y).trans (mul_le_mul_of_nonneg_right
    (le_max_left _ _) dist_nonneg),fun x =>
    (hgrad φ _ h₀.le (hs.1.mdifferentiable (by decide)) hLip x).trans (le_max_right _ _)⟩

end MAKH.TwoPoint
