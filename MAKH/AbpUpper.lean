module

public import MAKH.CTWZero

@[expose] public section

/-!
# Positive mass near the maximum of a normalized potential

Take the zero solution in the first slot of the relative contact
estimate. With ε = 1/2 all derivative and density bounds are for the
background alone. The sign of the second slot turns a lower contact
for the perturbed difference into an upper contact for the potential.
-/

noncomputable section
namespace MAKH.Abp

open MAKH.Intrinsic MAKH.AH MAKH.Strong Filter Topology Module Metric Set Bundle MeasureTheory
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

def upperCutoff (a : ℝ) (u : M → ℝ) (y : M) := max 0 (a - |u y|)

theorem upper_chart {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
    {p q : M} {K a D R : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hc : ChartBound n hw hχ K a D p q R)
    {u F G : M → ℝ} {b : ℝ}
    (h₀ : solution n hw hχ 0 G 0) (hG : ∀ y, |G y| ≤ K)
    (hu : solution n hw hχ u F b) (hneg : ∀ y, u y ≤ 0) (hq : u q = 0) :
    (a/4)^finrank ℝ E * μ.real (ball (0:E) 1) * (a/2) ≤
      D * ∫ x in ball 0 1, chartRead E p q R (upperCutoff a u) x ∂μ := by
  obtain ⟨hs,hR,ht,hy,hjac⟩ := hc
  let V := chartRead E p q R u
  let U := chartRead E p q R (0 : M → ℝ)
  let w₀ := difference U V (1/2)
  let w := tilt U V (1/2) a
  let g := chartRead E p q R (upperCutoff a u)
  have hv : ContDiffOn ℝ 2 V (closedBall 0 1) := chartRead_smooth hu.1 ⟨hR,ht⟩ hy
  have hu' : ContDiffOn ℝ 2 U (closedBall 0 1) := chartRead_smooth h₀.1 ⟨hR,ht⟩ hy
  have hw₀ : ContDiffOn ℝ 2 w₀ (closedBall 0 1) :=
    hu'.sub (contDiffOn_const.mul hv)
  have he (x) : w₀ x = -V x / 2 := by
    change 0 - (1-1/2) * V x = _
    ring
  have hz : w₀ 0 = 0 := by
    simp [he,V,chartRead,localPotential,rescale,(chartAt E p).left_inv hs,hq]
  have hmin : IsMinOn w₀ (closedBall 0 1) 0 := by
    apply isMinOn_iff.mpr
    intro x _
    rw [hz,he]
    exact div_nonneg (neg_nonneg.mpr (hneg _)) zero_le_two
  have ha' : 0 < a*(1/2) := by positivity
  obtain ⟨hcov,hpt⟩ := quadratic_contact ha' hw₀.continuousOn
    (hw₀.mono ball_subset_closedBall) hmin
  have hw' : ContDiffOn ℝ 2 w (ball 0 1) :=
    (hw₀.mono ball_subset_closedBall).add
      (contDiffOn_const.mul (contDiff_norm_sq ℝ).contDiffOn)
  let S := contactSet w (a*(1/2))
  have hS : MeasurableSet S := measurableSet_contactSet hw' _
  have hsub : S ⊆ ball 0 1 := fun _ hx ↦ hx.1
  have hdet : ∀ x ∈ S, |(fderiv ℝ (gradient w) x).det| ≤ D :=
    hjac _ _ _ _ _ _ h₀ hu hG a (1/2) ha le_rfl (by norm_num) (by norm_num)
  have hm := contact_volume μ (half_pos ha') hD.le hS hsub
    (fun x hx ↦ hw'.contDiffAt (isOpen_ball.mem_nhds (hsub hx))) (gradient_cover hcov) hdet
  rw [show a*(1/2)/2 = a/4 by ring] at hm
  have hgc : ContinuousOn g (closedBall 0 1) :=
    (continuousOn_const (c := (0:ℝ))).sup ((continuousOn_const (c := a)).sub hv.continuousOn.abs)
  have hi := (hgc.integrableOn_compact (isCompact_closedBall _ _) (μ := μ)).mono_set
    ball_subset_closedBall
  have hsc : IntegrableOn (fun _ ↦ a/2) S μ :=
    integrableOn_const ((measure_mono hsub).trans_lt measure_ball_lt_top).ne
  have hlow : ∀ x ∈ S, a/2 ≤ g x := by
    intro x hx
    have h := (hpt x hx).2.2
    change w₀ x + a * (1/2) * ‖x‖^2 ≤ w₀ 0 + a * (1/2) * ‖(0:E)‖^2 + _ at h
    rw [hz,he,norm_zero] at h
    change _ ≤ max 0 (a - |V x|)
    rw [abs_of_nonpos (show V x ≤ 0 from hneg _)]
    exact le_max_of_le_right (by linarith only [h,mul_nonneg ha'.le (sq_nonneg ‖x‖)])
  have hl := (setIntegral_mono_on hsc (hi.mono_set hsub) hS hlow).trans
    (setIntegral_mono_set hi (ae_of_all _ (fun _ ↦ le_max_left _ _))
      (ae_of_all _ fun _ ↦ hsub (a := _)))
  rw [setIntegral_const,smul_eq_mul] at hl
  refine (mul_le_mul_of_nonneg_right hm (half_pos ha).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hl hD.le

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [Nonempty M]

/-- Uniform lower bound on the mass of a fixed near-maximum region. -/
theorem upper_contact_region (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ (W : List (M × ℝ)) (A c : ℝ), 0 < A ∧ 0 < c ∧ (∀ P ∈ W, validPatch E P) ∧
      ∀ (u F : M → ℝ) (b : ℝ), solution n hw hχ u F b →
        c ≤ (atlasMeasure μ W).real {y | |u y| ≤ A} := by
  obtain ⟨G,hG⟩ := zero_solution hd hJ hw hχ
  obtain ⟨K,hK⟩ := ratio_bound hd hJ hw hχ
  have hG' (y) : |G y| ≤ K := by
    apply hK
    have h := hG.2.2.2 y
    change realWedge (potentialForm (0 : M → ℝ) _ _ y) _ ^ n = _ at h
    simpa only [zero_potentialForm,add_zero] using h
  obtain ⟨W,a,D,ρ,ha,hD,hρ,hW,hcover⟩ := uniform_charts hd hJ hw hχ K
  have hV : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ one_pos).ne' measure_ball_lt_top.ne
  let m := finrank ℝ E
  refine ⟨W,a,ρ^m * ((a/4)^m * μ.real (ball (0:E) 1) * (a/2)) / (D*a),
    ha,by positivity,hW,?_⟩
  intro u F b hu
  have hc := hu.1.continuous
  have hneg (y) : u y ≤ 0 :=
    (le_csSup (isCompact_range hc).bddAbove (mem_range_self y)).trans_eq hu.2.1
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have he : u q = 0 := le_antisymm (hneg q) (hu.2.1.symm.le.trans
    (csSup_le (range_nonempty _) (by rintro _ ⟨y,rfl⟩; exact hq (mem_univ y))))
  obtain ⟨⟨p,R⟩,hp,hr,hchart⟩ := hcover q
  have hh := upper_chart μ ha hD hchart hG hG' hu hneg he
  let g := upperCutoff a u
  have hg : Continuous g := continuous_const.max (continuous_const.sub hc.abs)
  have hn (y) : 0 ≤ g y := le_max_left _ _
  have ht := atlas_integral μ hp (hW _ hp) hchart.2.2.2.1 hρ hr hg hn
  let ν := atlasMeasure μ W
  have hν : IsFiniteMeasure ν := atlasMeasure_finite μ W
  let S := {y | |u y| ≤ a}
  have hS : MeasurableSet S := (isClosed_le hc.abs continuous_const).measurableSet
  have hi : Integrable g ν :=
    memLp_one_iff_integrable.mp (ContinuousMap.memLp ν ℝ (⟨g,hg⟩ : C(M,ℝ)))
  have hl : (∫ y, g y ∂ν) ≤ ν.real S * a := by
    have hz : ∀ y, y ∉ S → g y = 0 := fun y hy ↦
      max_eq_left (sub_nonpos.mpr (not_le.mp (show ¬ |u y| ≤ a from hy)).le)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,← smul_eq_mul,← setIntegral_const]
    exact setIntegral_mono_on hi.integrableOn (integrableOn_const (measure_ne_top ν S)) hS
      (fun y _ ↦ max_le ha.le (sub_le_self _ (abs_nonneg _)))
  rw [div_le_iff₀ (mul_pos hD ha)]
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg hρ.le _)).trans ?_
  rw [mul_left_comm, mul_comm _ (D*a), mul_assoc, mul_comm a]
  exact mul_le_mul_of_nonneg_left (ht.trans hl) hD.le

end MAKH.Abp
