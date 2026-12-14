module

public import MAKH.ViscIsometryBase
public import MAKH.CTWTraceC2
public import MAKH.Ascoli
public import TauCeti.Topology.MetricSpace.Holder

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

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [FiniteDimensional ℝ E] in
/-- Pull a chart estimate on a Euclidean ball back to the model space,
preserving all seminorms exactly. -/
theorem estimate_isometry (T : E ≃ₗᵢ[ℝ] W) {x : E} {R : ℝ}
    {u : E → ℝ} {K : ℝ} {α : ℝ≥0}
    (hu : ∀ z ∈ closedBall x R, ContDiffAt ℝ 2 u z)
    (hb : ∀ z ∈ closedBall (T x) R, JetBound K (u ∘ T.symm) z)
    (hh : HolderOnWith K.toNNReal α (Jet.d2 (u ∘ T.symm)) (closedBall (T x) R)) :
    (∀ z ∈ closedBall x R, JetBound K u z) ∧
    HolderOnWith K.toNNReal α (Jet.d2 u) (closedBall x R) := by
  have hmem (z) (hz : z ∈ closedBall x R) : T z ∈ closedBall (T x) R := by
    rwa [mem_closedBall,T.isometry.dist_eq,← mem_closedBall]
  have hd (z) (hz : z ∈ closedBall x R) : ContDiffAt ℝ 2 u (T.symm (T z)) := by
    simpa only [T.symm_apply_apply] using hu z hz
  constructor
  · intro z hz
    obtain ⟨hv,hg,hh'⟩ := hb _ (hmem z hz)
    change ‖Jet.d2 (u ∘ T.symm) (T z)‖ ≤ K at hh'
    rw [ViscIsometry.norm_d2_comp T.symm (hd z hz),T.symm_apply_apply] at hh'
    rw [ViscIsometry.norm_fderiv_comp T.symm (hd z hz),T.symm_apply_apply] at hg
    rw [Function.comp_apply,T.symm_apply_apply] at hv
    exact ⟨hv,hg,hh'⟩
  refine HolderOnWith.of_dist_le ?_
  intro y hy z hz
  have h := hh.dist_le (hmem y hy) (hmem z hz)
  rw [dist_eq_norm,ViscIsometry.norm_d2_sub_comp T.symm (hd y hy) (hd z hz),
    T.symm_apply_apply,T.symm_apply_apply,T.isometry.dist_eq] at h
  exact (dist_eq_norm (Jet.d2 u y) (Jet.d2 u z)).trans_le h

omit [FiniteDimensional ℝ E] in
/-- A scalar Holder estimate transforms under the isometry. The factor
two is the real-trace normalization of the canonical equation. -/
theorem scale_source (T : E ≃ₗᵢ[ℝ] W) {x : E} {R : ℝ}
    {f : E → ℝ} {α H : ℝ≥0} (hf : HolderOnWith H α f (closedBall x R)) :
    HolderOnWith (2*H) α (fun z ↦ 2 * f (T.symm z)) (closedBall (T x) R) := by
  have hmem (z) (hz : z ∈ closedBall (T x) R) : T.symm z ∈ closedBall x R := by
    rw [mem_closedBall,← T.isometry.dist_eq,T.apply_symm_apply]
    exact mem_closedBall.mp hz
  refine HolderOnWith.of_dist_le ?_
  intro y hy z hz
  have h := hf.dist_le (hmem y hy) (hmem z hz)
  rw [T.symm.isometry.dist_eq,Real.dist_eq] at h
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)] in
theorem local_smooth {f : M → ℝ} (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) (p : M) {z : E}
    (hz : z ∈ (chartAt E p).target) : ContDiffAt ℝ ∞ (localPotential E f p) z := by
  have h : ContMDiffAt I₀ I₀ ∞ (chartAt E p).symm z :=
    (contMDiffOn_chart_symm z hz).contMDiffAt ((chartAt E p).open_target.mem_nhds hz)
  exact ((hf _).comp z h).contDiffAt

end MAKH.TraceSchauder

