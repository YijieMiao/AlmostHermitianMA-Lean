module

public import MAKH.ViscUpperMax
public import MAKH.ViscUpperC2

@[expose] public section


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

set_option maxHeartbeats 1800000

/-- Upper semicontinuous differences satisfy the small-amplitude
barrier inequality, directly from the real chart equation. -/
theorem upper_local (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ φ F b) (hv : UpperSemicontinuous v) (htest : PositiveUpper n hw hχ v F b) (p : M) :
    ∃ (t : Set E) (l L B : ℝ), IsOpen t ∧ chartAt E p p ∈ t ∧
      UpperSemicontinuousOn (localPotential E (v-φ) p) t ∧ 0 < l ∧
      SmallBarriers t (localPotential E (v-φ) p) l L B := by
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
  have hw' : UpperSemicontinuous (v-φ) := by
    rw [sub_eq_add_neg]
    exact hv.add hu.1.continuous.neg.upperSemicontinuous
  have hc : UpperSemicontinuousOn (localPotential E (v-φ) p) s :=
    (hw'.upperSemicontinuousOn univ).comp
      ((chartAt E p).continuousOn_symm.mono (by simp [s,mfld_simps])) (mapsTo_univ _ _)
  refine ⟨ball (chartAt E p p) r, K⁻¹, ((2*n : ℝ)*k⁻¹), ((n : ℝ)*(D*(k⁻¹+k⁻¹))),
    isOpen_ball, mem_ball_self hr, hc.mono (ball_subset_closedBall.trans hrsub),
    inv_pos.mpr hK, ?_⟩
  intro y a
  have hpert := positive_perturbation hcomp
    (fun _ hz ↦ hs.contDiffOn_iff.mp hj (hrsub hz))
    (fun _ hz ↦ hω.continuousAt (hs.mem_nhds (hrsub hz)))
    (fun _ hz ↦ hs.contDiffOn_iff.mp hφ (hrsub hz))
    (fun z hz ↦ hA z (hrsub hz)) (barrier 1 a y) (barrier_smooth 1 a y)
  filter_upwards [hpert.filter_mono nhdsWithin_le_nhds] with ε hε
  intro z hz hmax
  let q := -barrier ε a y
  have hq : ContDiffAt ℝ 2 q z := (barrier_smooth ε a y z).neg
  have hzc := ball_subset_closedBall hz
  have hzs := hrsub hzc
  have hf := hs.contDiffOn_iff.mp hφ hzs
  have hder := (hs.contDiffOn_iff.mp hj hzs).differentiableAt_one
  let f := localPotential E φ p
  have he : localPotential E v p - (f+q) = localPotential E (v-φ) p - q := by
    ext y
    simp only [f,localPotential,Function.comp_apply,Pi.sub_apply,Pi.add_apply,sub_add_eq_sub_sub]
  have hpos : ∀ X, X ≠ 0 →
      0 < localForm (inFrame J p) (inFrameForm ωg p) (f+q) z X (inFrame J p z X) := by
    have h := hε z hzc
    have hb' : ε • barrier 1 a y = barrier ε a y := by
      ext X
      simp [barrier]
    rw [hb',sub_eq_add_neg] at h
    exact h
  have hcone : testCone J ωg p z (f+q) := by
    intro X
    by_cases hX : X = 0
    · simp [hX]
    exact (hpos X hX).le
  obtain ⟨c,ha,hge⟩ := PositiveUpper.c2 hd hJ htest p z hzs (f+q) (hf.add hq)
    (by rw [he]; unfold q; rwa [sub_neg_eq_add]) hpos
  refine visc_density_subsolution hd hq hder (hjj z hzs) _ _
    (localForm_skew (hsk z hzs)) (localForm_type (hjj z hzs) (ht z hzs)) hcone
    (localForm_skew (hsk z hzs)) (localForm_type (hjj z hzs) (ht z hzs)) (hA z hzs)
    ?_ ?_ hk hK (fun X ↦ (hb z hzc X).1) (fun X ↦ (hb z hzc X).2) (hD ⟨z,hzc,rfl⟩)
  · let d := Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + b)
    have hd₀ : 0 < d := Real.exp_pos _
    refine ⟨c/d, (one_le_div hd₀).mpr hge, ?_⟩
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

/-- Upper semicontinuous comparison with a classical solution at the
same additive constant. No lower tests, a priori continuity or lower
bound for v are needed. -/
theorem upper_unique [CompactSpace M] [ConnectedSpace M]
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ φ F b) (hv : UpperSemicontinuous v)
    (hn : sSup (Set.range v) = 0) (ht : PositiveUpper n hw hχ v F b) : v = φ :=
  usc_normalized_unique hv hu.1.continuous hn hu.2.1 (upper_local hd hJ hu hv ht)

end MAKH.AH

