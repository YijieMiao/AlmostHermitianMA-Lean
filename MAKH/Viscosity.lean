module

public import MAKH.ViscDensity
public import MAKH.ViscStrong
public import MAKH.ViscTests

@[expose] public section

/-! Corollary 4.2: comparison of continuous viscosity solutions with
a classical pair. No assumption of regularity for the difference. -/

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {φ v F : M → ℝ} {b c : ℝ}

theorem viscosity_local (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ φ F b) (hv : viscosity n hw hχ v F b) (p : M) :
    ∃ (t : Set E) (l L B : ℝ), IsOpen t ∧ chartAt E p p ∈ t ∧
      ContinuousOn (localPotential E (v-φ) p) t ∧ 0 < l ∧
      ∀ z ∈ t, UpperAt (localPotential E (v-φ) p) l L B z := by
  let s := (extChartAt 𝓘(ℝ,E) p).target
  have hs : IsOpen s := by simpa [s,mfld_simps] using (chartAt E p).open_target
  have hx : chartAt E p p ∈ s := mem_extChartAt_target p
  obtain ⟨hj,hω,hφ,_,hjj,ht,hA,_,hsk,_⟩ := chart_comparison hJ hu hu p
  obtain ⟨r,hr,hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
  have hcomp := isCompact_closedBall (chartAt E p p) r
  obtain ⟨k,K,hk,hK,hb⟩ := localForm_bounds hcomp
    (fun _ hz ↦ hs.contDiffOn_iff.mp hj (hrsub hz))
    (fun _ hz ↦ hω.continuousAt (hs.mem_nhds (hrsub hz)))
    (fun _ hz ↦ hs.contDiffOn_iff.mp hφ (hrsub hz))
    (fun z hz ↦ hA z (hrsub hz))
  obtain ⟨D,hD⟩ := hcomp.bddAbove_image
    (((hj.fderiv_of_isOpen (m := 0) hs (by simp)).continuousOn.norm).mono hrsub)
  have hc : ContinuousOn (localPotential E (v-φ) p) s := by
    apply (hv.1.sub hu.1.continuous).comp_continuousOn
    exact (chartAt E p).continuousOn_symm.mono (by simp [s,mfld_simps])
  refine ⟨ball (chartAt E p p) r, K⁻¹, ((2*n : ℝ)*k⁻¹), ((n : ℝ)*(D*(k⁻¹+k⁻¹))),
    isOpen_ball, mem_ball_self hr, hc.mono (ball_subset_closedBall.trans hrsub),
    inv_pos.mpr hK, ?_⟩
  intro z hz q hq hmax
  have hzc := ball_subset_closedBall hz
  have hzs := hrsub hzc
  have hf := hs.contDiffOn_iff.mp hφ hzs
  have hder := (hs.contDiffOn_iff.mp hj hzs).differentiableAt_one
  let f := localPotential E φ p
  have he : localPotential E v p - (f+q) = localPotential E (v-φ) p - q := by
    ext y
    simp only [f,localPotential,Function.comp_apply,Pi.sub_apply,Pi.add_apply,sub_add_eq_sub_sub]
  obtain ⟨hcone,a,ha,hge⟩ := (hv.2.2 p z hzs (f+q) (hf.add hq)).1 (by rwa [he])
  refine visc_density_subsolution hd hq hder (hjj z hzs) _ _
    (localForm_skew (hsk z hzs)) (localForm_type (hjj z hzs) (ht z hzs)) hcone
    (localForm_skew (hsk z hzs)) (localForm_type (hjj z hzs) (ht z hzs)) (hA z hzs)
    ?_ ?_ hk hK (fun X ↦ (hb z hzc X).1) (fun X ↦ (hb z hzc X).2) (hD ⟨z,hzc,rfl⟩)
  · let d := Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + b)
    have hd₀ : 0 < d := Real.exp_pos _
    refine ⟨a/d, (one_le_div hd₀).mpr hge, ?_⟩
    rw [local_equation hJ hu p hzs,smul_smul,div_mul_cancel₀ _ hd₀.ne']
    exact ha
  · intro X
    have hdif := Chart.complexHessian_sub (hf.add hq) hf hder X (inFrame J p z X)
    have hsimp : (fun y ↦ localPotential E φ p y + q y - localPotential E φ p y) = q := by
      ext y
      simp
    rw [hsimp] at hdif
    rw [localForm_apply,localForm_apply,hdif]
    change (_ + Chart.complexHessian _ (fun y ↦ localPotential E φ p y + q y) _ _ _ - _) = _
    ring

theorem viscosity_unique [CompactSpace M] [ConnectedSpace M]
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ φ F b) (hv : viscosity n hw hχ v F c) :
    v = φ ∧ c = b := by
  have hc := viscosity_constant hd hJ hu hv
  subst c
  exact ⟨visc_normalized_unique hv.1 hu.1.continuous hv.2.1 hu.2.1
    (viscosity_local hd hJ hu hv),rfl⟩

end MAKH.AH
