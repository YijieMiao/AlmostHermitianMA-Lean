module

public import MAKH.CTWSolveLinear

@[expose] public section
noncomputable section

open Bundle Module Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

namespace MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
 {J : EndField E M} {ωg : TwoField E M}
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]


/-- Identify a Banach derivative of an actual nonlinear exterior-power
residual with the canonical trace. The rank-one term cancels pointwise. -/
theorem canonical_of_residual (hw : IsPositiveForm J ωg)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (m : X →L[ℝ] ℝ) (e : Y)
    (he : ∀ p, ev e p = 1) {A : X → Y}
    (hdA : HasStrictFDerivAt A (L - m.smulRight e) 0)
    (hA : ∀ᶠ z in 𝓝 (0:X), ∀ p,
      realWedge (potentialForm (ev (ι z)) (inFrame J) (atCenter ωg) p)
        (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (ev (A z) p + m z) • realWedge (atCenter ωg p) (center_skew hw p) ^ n) :
    ∀ z, Canonical n hw (ev (ι z)) (ev (L z)) := by
  intro z p
  have hz : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const z
  have hd : HasFDerivAt A (L - m.smulRight e) ((0 : ℝ) • z) := by
    rw [zero_smul]
    exact hdA.hasFDerivAt
  have hD := hd.comp_hasDerivAt 0 hz
  have hm := m.hasFDerivAt.comp_hasDerivAt 0 hz
  let F := (ContinuousMap.evalCLM ℝ p).comp ev
  have hp := F.hasFDerivAt.comp_hasDerivAt 0 hD
  refine ⟨fun t => ev (A (t • z)) p + m (t • z), ?_, ?_⟩
  · have he' : F ((L - m.smulRight e) z) + m z = ev (L z) p := by
      change ev (L z - m z • e) p + m z = _
      rw [map_sub,map_smul]
      change ev (L z) p - m z * ev e p + m z = _
      rw [he,mul_one,sub_add_cancel]
    rw [← he']
    exact hp.add hm
  · have ht : Tendsto (fun t : ℝ => t • z) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using hz.continuousAt.tendsto
    filter_upwards [ht.eventually hA] with t h
    have hform : potentialForm (ev (ι (t • z))) (inFrame J) (atCenter ωg) p =
        atCenter ωg p + t • direction (inFrame J p) (localPotential E (ev (ι z)) p)
          (chartAt E p p) := by
      ext v w
      rw [map_smul,map_smul,potentialForm_apply]
      simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,direction_apply]
      exact congrArg (atCenter ωg p v w + ·) (complex_smul _ _ t _ _ _)
    have hwedge (B C : Tensor E) (hB : ∀ v w, B v w = -B w v)
        (hC : ∀ v w, C v w = -C w v) (hBC : B = C) :
        realWedge B hB ^ n = realWedge C hC ^ n := by subst B; rfl
    exact (hwedge _ _ _ _ hform).symm.trans (h p)

end MAKH.CTW
