module

public import MAKH.CTWSolveGeometry
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.BumpFunction

@[expose] public section
noncomputable section

open FiberBundle TauCeti.Manifold Bundle Module Filter Set Topology MeasureTheory
open scoped Manifold ContDiff InnerProductSpace

namespace MAKH.CTW

open Intrinsic Strong Chart AH MAKH.Riemannian

set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  [T2Space M]

local notation "I₀" => 𝓘(ℝ,E)


omit [RiemannianBundle fun x : M => TangentSpace I₀ x] in
/-- Continuity of all derivatives of smooth scalars in a given section
implies continuity of that section. Test local coordinates times a bump. -/
theorem continuous_of_tests (B : ∀ p : M, TangentSpace I₀ p)
    (hb : ∀ u : M → ℝ, ContMDiff I₀ 𝓘(ℝ) ∞ u →
      Continuous fun p => mvfderiv I₀ u p (B p)) :
    Continuous fun p => (⟨p,B p⟩ : TangentBundle I₀ M) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply (FiberBundle.continuousAt_section E (s:=B) p).mpr
  let A : M → E := fun x => (trivializationAt E (TangentSpace I₀) p ⟨x,B x⟩).2
  have ht (l : E →L[ℝ] ℝ) : ContinuousAt (fun x => l (A x)) p := by
    let b : SmoothBumpFunction I₀ p := Classical.arbitrary _
    let u : M → ℝ := fun x => b x • l (chartAt E p x)
    have hu : ContMDiff I₀ 𝓘(ℝ) ∞ u :=
      b.contMDiff_smul (l.contMDiff.comp_contMDiffOn contMDiffOn_chart)
    have hs : u =ᶠ[𝓝 p] (l ∘ chartAt E p) := by
      filter_upwards [b.eventuallyEq_one] with x hx
      change b x = 1 at hx
      simp [u,hx]
    apply (hb u hu).continuousAt.congr
    filter_upwards [eventually_eventually_nhds.mpr hs,
      (chartAt E p).open_source.mem_nhds (mem_chart_source E p)] with x hx h
    change u =ᶠ[𝓝 x] l ∘ chartAt E p at hx
    rw [hx.mvfderiv_eq, mvfderiv, mfderiv_comp x
      (l.contMDiff (n:=∞) _ |>.mdifferentiableAt (by simp))
      (mdifferentiableAt_atlas (ChartedSpace.chart_mem_atlas _) h),
      mfderiv_chartAt_eq_tangentCoordChange h,mfderiv_eq_fderiv,l.fderiv]
    rfl
  let e := stdOrthonormalBasis ℝ E
  have h : A = (fun x => ∑ i, ⟪e i,A x⟫_ℝ • e i) := by
    funext x
    simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr (A x)).symm
  change ContinuousAt A p
  rw [h]
  simp only [ContinuousAt]
  exact tendsto_finsetSum _ fun i _ => (ht (innerSL ℝ (e i))).smul continuousAt_const

variable [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

/-- The drift in the canonical linearization is a continuous tangent field. -/
theorem continuous_trace_drift (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ) :
    ∃ B : ∀ p : M, TangentSpace I₀ p,
      (Continuous fun p => (⟨p,B p⟩ : TangentBundle I₀ M)) ∧
      ∀ u f : M → ℝ, ContMDiff I₀ 𝓘(ℝ) 2 u → Canonical n hw u f →
        ∀ p, 2 * f p = laplaceBeltrami I₀ u p + ⟪mgradient I₀ u p,B p⟫_ℝ := by
  obtain ⟨B,hB⟩ := exists_trace_drift hd hJ hw hg
  refine ⟨B,continuous_of_tests B ?_,hB⟩
  intro u hu
  let p : M := Classical.arbitrary M
  obtain ⟨V,f,_,hf,hc,_⟩ := exists_normalized_deriv (μ:=Measure.dirac p)
    hd hJ hw (hu.of_le (by simp))
  have h : (fun p => mvfderiv I₀ u p (B p)) =
      fun p => 2 * f p - laplaceBeltrami I₀ u p := by
    funext q
    rw [hB _ _ (hu.of_le (by simp)) hf q, inner_mgradient,add_sub_cancel_left]
  rw [h]
  exact (continuous_const.mul hc).sub (continuous_laplaceBeltrami (hu.of_le (by simp)))

end MAKH.CTW
