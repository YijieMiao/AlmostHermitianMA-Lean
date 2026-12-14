module

public import MAKH.TraceSchauderCoefficients
public import MAKH.TraceSchauderTransfer

@[expose] public section

noncomputable section
open Set Metric Topology Filter TopologicalSpace Bundle Module
open MAKH.Chart MAKH.AH MAKH.CTW
open scoped Manifold ContDiff NNReal
namespace MAKH.TraceSchauder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000

variable {m : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (m+1))

/-- Linearized canonical equation on a compact chart ball in an arbitrary
finite-dimensional real inner product space. No uniform bound for any
derivative of the unknown is assumed. -/
theorem canonical_ball (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (T : E ≃ₗᵢ[ℝ] W) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    (p : M) (x : E) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    (ht : closedBall x R ⊆ (chartAt E p).target) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f y : M → ℝ) (C : ℝ≥0),
    ContMDiff I₀ 𝓘(ℝ) ∞ f → (∀ z, |f z| ≤ C) →
    HolderOnWith C α (localPotential E y p) (closedBall x R) →
    Canonical n hw f y →
    (∀ z ∈ closedBall x (R/2), JetBound (K*C) (localPotential E f p) z) ∧
    HolderOnWith (K*C).toNNReal α (Jet.d2 (localPotential E f p)) (closedBall x (R/2)) := by
  let L := T.toContinuousLinearEquiv
  let Ω : Opens W := ⟨T.symm ⁻¹' (chartAt E p).target,
    (chartAt E p).open_target.preimage T.symm.continuous⟩
  have hmap : MapsTo L.symm Ω (extChartAt I₀ p).target := by
    intro z hz
    have hz' : L.symm z ∈ (chartAt E p).target := hz
    simpa [mfld_simps] using hz'
  have hmem (z) (hz : z ∈ closedBall (T x) R) : T.symm z ∈ closedBall x R := by
    rw [mem_closedBall,← T.isometry.dist_eq,T.apply_symm_apply]
    exact mem_closedBall.mp hz
  have hsub : closedBall (T x) R ⊆ Ω := fun z hz ↦ ht (hmem z hz)
  obtain ⟨a,b,ha,hb,hp,heq⟩ := local_trace_c2 hd hJ hw p L Ω hmap
  obtain ⟨K,hK,h⟩ := smooth_coefficients (T x) hR hR₁ hα hα'
    (fun i j ↦ (ha i j).mono hsub) (hb.mono hsub) (fun z hz ↦ hp z (hsub hz))
  refine ⟨K*2, by positivity,?_⟩
  intro f y C hf hm hh hy
  let u := localPotential E f p
  let g := localPotential E y p
  have hu (z) (hz : z ∈ closedBall x R) : ContDiffAt ℝ ∞ u z :=
    local_smooth hf p (ht hz)
  have hu' (z) (hz : z ∈ closedBall (T x) R) : ContDiffAt ℝ 3 (u ∘ T.symm) z :=
    ((hu _ (hmem z hz)).comp z T.symm.contDiff.contDiffAt).of_le (by simp)
  have hm' (z) (_hz : z ∈ closedBall (T x) R) : |(u ∘ T.symm) z| ≤ ((2*C:ℝ≥0):ℝ) := by
    push_cast
    exact (hm _).trans (le_mul_of_one_le_left C.coe_nonneg (by norm_num))
  have htr := h (2*C) (u ∘ T.symm) (fun z ↦ 2*g (T.symm z)) hu' hm' (scale_source T hh)
    (fun z hz ↦ (heq f y (hf.of_le (by simp)) hy _ (hsub hz)).symm)
  rw [show K*((2*C:ℝ≥0):ℝ) = K*2*(C:ℝ) by push_cast; ring] at htr
  exact estimate_isometry T
    (fun z hz ↦ (hu z (closedBall_subset_closedBall (half_le_self hR.le) hz)).of_le (by simp))
    htr.1 htr.2

end MAKH.TraceSchauder

