module

public import MAKH.CTWContinueMixed
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

/-- Choose one scalar coordinate on the top exterior power, nonzero at
the centre. Its pullback to the chart source is a smooth scalar function. -/
theorem local_volume_coordinate (hd : finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (p : M) :
    ∃ L : ExteriorAlgebra ℝ (Dual ℝ E) →ₗ[ℝ] ℝ,
      let D := fun q ↦ L (realWedge (inFrameForm ωg p (chartAt E p q))
        (form_skew hw _ _) ^ n)
      D p ≠ 0 ∧ ∀ q ∈ (chartAt E p).source, ContMDiffAt I₀ 𝓘(ℝ) ∞ D q := by
  let c := extChartAt I₀ p
  let z := c p
  have hz : z ∈ c.target := mem_extChartAt_target p
  have ho : IsOpen c.target := by simpa [c,mfld_simps] using (chartAt E p).open_target
  have hne := realWedge_power_ne_zero hd _ (frame_square hJ p hz) _ (form_skew hw p z)
    (form_type hw p hz) (inFrameForm_positive hw p hz)
  obtain ⟨v,hn⟩ : ∃ v : Fin (2*n) → E,
      wedgeEval v (realWedge (inFrameForm ωg p z) (form_skew hw p z) ^ n) ≠ 0 := by
    by_contra! hall
    exact hne (wedgeEval_ext (wedge_two_pow_mem (asRealWedge_mem _ _) n)
      (Submodule.zero_mem _) (fun v => by rw [map_zero]; exact hall v))
  refine ⟨wedgeEval v, hn, fun q hq ↦ ?_⟩
  have hq' : c q ∈ c.target := c.map_source (by simpa [c,mfld_simps] using hq)
  have hs := contDiffAt_wedge_power (x := c q) (m := ∞) (inFrameForm ωg p) (form_skew hw p)
    (fun X Y ↦ ((ho.contDiffOn_iff.mp (hw.1 p) hq').clm_apply
      (contDiffAt_const (c := X))).clm_apply (contDiffAt_const (c := Y))) n (wedgeEval v)
  exact (contMDiffAt_iff_contDiffAt.mpr hs).comp q
    (contMDiffAt_extChartAt' (I := I₀) (n := ∞) hq)

end MAKH.CTW
