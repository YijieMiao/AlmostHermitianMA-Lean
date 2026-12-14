/-
The two path-length calculations adapt the corresponding computations of
Sébastien Gouëzel in Mathlib.Geometry.Manifold.Riemannian.Basic,
Copyright (c) 2025 Sébastien Gouëzel. Released under Apache 2.0.
Here both endpoints vary in a common neighborhood.
-/
module

public import MAKH.Mollify
public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

@[expose] public section

/-! The two-point chart comparison intrinsic to a continuous Riemannian metric. -/

noncomputable section

open Bundle Set MeasureTheory Manifold Filter Metric
open scoped ENNReal NNReal ContDiff Topology

namespace MAKH.Mollify

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) 1 M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

local notation "Xmodel" => 𝓘(ℝ,E)

section

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

private theorem pull_segment (x : M) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∃ V ∈ 𝓝 (chartAt E x x), ∀ u ∈ V, ∀ v ∈ V,
      dist ((chartAt E x).symm u) ((chartAt E x).symm v) ≤ C * dist u v := by
  obtain ⟨C,_,hC⟩ := eventually_eNorm_mfderivWithin_symm_extChartAt_lt Xmodel x
  have hn := inter_mem (extChartAt_target_mem_nhdsWithin (I := Xmodel) x) hC
  have hrange : range Xmodel = univ := by simp
  rw [hrange, nhdsWithin_univ] at hn
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  let c := extChartAt Xmodel x
  refine ⟨C, C.coe_nonneg, ball (c x) r, ball_mem_nhds _ hr, ?_⟩
  intro u hu v hv
  let η := ContinuousAffineMap.lineMap (R := ℝ) u v
  let γ := c.symm ∘ η
  have hη : MapsTo η (Icc 0 1) (ball (c x) r) := by
    change Icc 0 1 ⊆ η ⁻¹' (ball (c x) r)
    rw [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap]
    exact (convex_ball _ _).segment_subset hu hv
  have htarget : MapsTo η (Icc 0 1) c.target := fun _ ht => (hsub (hη ht)).1
  have hs : CMDiff[Icc 0 1] 1 η := contMDiffOn_iff_contDiffOn.mpr η.contDiff.contDiffOn
  have hγ : riemannianEDist Xmodel (c.symm u) (c.symm v) ≤ pathELength Xmodel γ 0 1 :=
    riemannianEDist_le_pathELength ((contMDiffOn_extChartAt_symm x).comp hs htarget)
      (by simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]) (by simp [γ,η,ContinuousAffineMap.coe_lineMap_eq]) zero_le_one
  have hlength : pathELength Xmodel γ 0 1 ≤ C * edist u v := by
    rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
      ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    apply setLIntegral_mono' measurableSet_Icc
    intro t ht
    have he : mfderiv[Icc 0 1] γ t =
        (mfderiv[range Xmodel] c.symm (η t)) ∘L (mfderiv[Icc 0 1] η t) := by
      apply mfderivWithin_comp
      · exact mdifferentiableWithinAt_extChartAt_symm (htarget ht)
      · exact hs.mdifferentiableOn one_ne_zero t ht
      · exact fun _ _ => by rw [hrange]; exact mem_univ _
      · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
        exact uniqueDiffOn_Icc zero_lt_one t ht
    rw [he, ContinuousLinearMap.comp_apply]
    apply (ContinuousLinearMap.le_opENorm _ _).trans
    rw [hrange]
    apply mul_le_mul' (hsub (hη ht)).2.le
    simp only [mfderivWithin_eq_fderivWithin]
    exact le_rfl
  rw [← IsRiemannianManifold.out] at hγ
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (edist_ne_top u v)) (hγ.trans hlength)
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← dist_edist, ← dist_edist] at he
  exact he

private theorem push_path (x : M) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      dist (chartAt E x y) (chartAt E x z) ≤ C * dist y z := by
  obtain ⟨C,hC,hc⟩ := eventually_eNorm_mfderiv_extChartAt_lt Xmodel x
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (chart_source_mem_nhds E x) hc)
  refine ⟨C,C.coe_nonneg,ball x (r/4),ball_mem_nhds _ (by positivity),?_⟩
  intro y hy z hz
  rw [mem_ball] at hy hz
  let c := extChartAt Xmodel x
  change dist (c y) (c z) ≤ _ * dist y z
  by_contra! hbad
  have hp : 0 < (C : ℝ) := hC
  let b := min (r/2) (dist (c y) (c z)/C)
  have hb : dist y z < b := by
    refine lt_min ?_ ((lt_div_iff₀ hp).mpr (by rwa [mul_comm]))
    linarith [dist_triangle_right y z x]
  have hbe : riemannianEDist Xmodel y z < ENNReal.ofReal b := by
    rw [← IsRiemannianManifold.out, edist_lt_ofReal]
    exact hb
  obtain ⟨γ,h0,h1,hs,hℓ,_⟩ := exists_lt_locally_constant_of_riemannianEDist_lt hbe zero_lt_one
  have hγ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ball x r := by
    have htℓ : edist y (γ t) < ENNReal.ofReal b := by
      rw [IsRiemannianManifold.out (I := Xmodel)]
      exact ((riemannianEDist_le_pathELength hs.contMDiffOn h0 rfl ht.1).trans
        (pathELength_mono le_rfl ht.2)).trans_lt hℓ
    have hty := (edist_lt_ofReal.mp htℓ).trans_le (min_le_left _ _)
    rw [mem_ball]
    linarith [dist_triangle_left (γ t) x y]
  let f := c ∘ γ
  have hsrc : MapsTo γ (Icc 0 1) (chartAt E x).source := fun t ht => (hsub (hγ t ht)).1
  have hf : CMDiff[Icc 0 1] 1 f :=
    contMDiffOn_extChartAt.comp (I' := Xmodel) hs.contMDiffOn hsrc
  have hlength : edist (c y) (c z) ≤ C * pathELength Xmodel γ 0 1 := by
    rw [edist_comm, eDist_eq_eNorm_sub, show c z = f 1 by simp [f,h1],
      show c y = f 0 by simp [f,h0]]
    calc
      _ ≤ ∫⁻ t in Icc 0 1, ‖derivWithin f (Icc 0 1) t‖ₑ :=
        eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc
          (contMDiffOn_iff_contDiffOn.mp hf) zero_le_one
      _ = ∫⁻ t in Icc 0 1, ‖mfderiv[Icc 0 1] f t 1‖ₑ := by
        simp_rw [← fderivWithin_derivWithin, mfderivWithin_eq_fderivWithin]
        rfl
      _ ≤ _ := by
        rw [pathELength_eq_lintegral_mfderivWithin_Icc,
          ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        have he : mfderiv[Icc 0 1] f t =
            (mfderiv% c (γ t)) ∘L (mfderiv[Icc 0 1] γ t) := by
          apply mfderiv_comp_mfderivWithin
          · exact mdifferentiableAt_extChartAt (hsrc ht)
          · exact (hs.mdifferentiable one_ne_zero).mdifferentiableOn _ ht
          · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
            exact uniqueDiffOn_Icc zero_lt_one t ht
        rw [he, ContinuousLinearMap.comp_apply]
        exact (ContinuousLinearMap.le_opENorm _ _).trans
          (mul_le_mul' (hsub (hγ t ht)).2.le le_rfl)
  have hlt : edist (c y) (c z) < ENNReal.ofReal ((C : ℝ) * b) := by
    rw [ENNReal.ofReal_mul hp.le, ENNReal.ofReal_coe_nnreal]
    exact hlength.trans_lt (ENNReal.mul_lt_mul_right (by positivity) ENNReal.coe_ne_top hℓ)
  have hbb : b ≤ dist (c y) (c z)/C := min_le_right _ _
  exact (edist_lt_ofReal.mp hlt).not_ge
    ((mul_le_mul_of_nonneg_left hbb hp.le).trans_eq (mul_div_cancel₀ _ hp.ne'))

end

/-- Local two-point bilipschitz comparison follows from the intrinsic metric.
No uniform bound on arbitrarily long charts is needed. -/
theorem riemannian_chart_distance : ChartDistance E M := by
  intro x
  obtain ⟨A,_,U,hU,hfor⟩ := push_path (E := E) x
  obtain ⟨B,_,V,hV,hback⟩ := pull_segment (E := E) x
  refine ⟨max 1 (max A B), le_max_left _ _, ⟨U,hU,?_⟩, ⟨V,hV,?_⟩⟩
  · intro y hy z hz
    exact (hfor y hy z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) dist_nonneg)
  · intro y hy z hz
    exact (hback y hy z hz).trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) dist_nonneg)

end MAKH.Mollify
