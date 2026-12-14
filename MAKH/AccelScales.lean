module
public import MAKH.AccelDet

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000
open MAKH.Riemannian MAKH.AH MeasureTheory MAKH.Profile
open scoped RealInnerProductSpace
open MAKH.Paired (law_int ae_segment)
local notation "S₀" => MAKH.Paired.segment

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MAKH.Paired (matVal)
open MAKH.OrbitCenter (base)
variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

/-- A single small-radius and large-scale cut works for every direction.
H is fixed before choosing the two parameters of the weight. -/
theorem scales {H G : ℝ} (hH : 0 ≤ H) (hG : 0 ≤ G) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧
      ∀ {r L t : ℝ}, 0 < r → r < δ → K ≤ L → 0 ≤ t → t ≤ 2*G →
      r*G ≤ 1 ∧ 1 ≤ L ∧ t*(4*r) ≤ 1 ∧ t^2 ≤ L ∧ H*(r+L⁻¹)*t^2 ≤ 1 := by
  let K := 2*H*(2*G)^2 + (2*G)^2 + 8*G + 1
  have hK : 0 < K := by unfold K; positivity
  have h₁ : 1 ≤ K := by unfold K; linarith only [mul_nonneg hH (sq_nonneg (2*G)),hG,sq_nonneg (2*G)]
  have h₂ : (2*G)^2 ≤ K := by unfold K; linarith only [mul_nonneg hH (sq_nonneg (2*G)),hG]
  have h₃ : 8*G ≤ K := by unfold K; linarith only [mul_nonneg hH (sq_nonneg (2*G)),sq_nonneg (2*G)]
  have h₄ : 2*H*(2*G)^2 ≤ K := by unfold K; linarith only [hG,sq_nonneg (2*G)]
  refine ⟨K⁻¹,K,by positivity,hK,?_⟩
  intro r L t hr hr' hL ht ht'
  have hL' := hK.trans_le hL
  have hG' : 8*G*r ≤ 1 := (mul_le_mul_of_nonneg_right h₃ hr.le).trans (by
    rw [mul_comm]; rw [← one_div] at hr'; exact ((lt_div_iff₀ hK).mp hr').le)
  have hsq := pow_le_pow_left₀ ht ht' 2
  refine ⟨by linarith only [hG'],h₁.trans hL,
    by linarith only [hG',mul_le_mul_of_nonneg_right ht' hr.le],hsq.trans (h₂.trans hL),?_⟩
  calc
    _ ≤ H*(K⁻¹+K⁻¹)*(2*G)^2 := by gcongr
    _ = (2*H*(2*G)^2)*K⁻¹ := by ring
    _ ≤ 1 := by simpa [hK.ne'] using mul_le_mul_of_nonneg_right h₄ (inv_nonneg.mpr hK.le)

private theorem scaled_covector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V →L[ℝ] ℝ} {l Λ G : ℝ} (hl : 0<l) (hb : l≤Λ) (hg : ‖f‖≤G) :
    ‖l • f‖ ≤ Λ*G := by
  rw [norm_smul,Real.norm_of_nonneg hl.le]
  exact mul_le_mul hb hg (norm_nonneg _) (hl.le.trans hb)

set_option synthInstance.maxSize 4096 in
theorem weight_bounds {x : M} {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ)
    {G a d M₀ : ℝ} (ha : 0 < a) (hd : 0 < d) (h₀ : -M₀ ≤ φ x)
    (hg : ‖mvfderiv I₀ φ x‖ ≤ G) :
    let ξ := fderiv ℝ (base (I:=I₀) (fun y => profilePhi a d (φ y)) x) 0
    let Λ := a * Real.exp (d*M₀)
    a * Real.exp (-d*φ x) ≤ Λ ∧ ‖ξ‖ ≤ Λ*G := by
  intro ξ Λ
  let W := base (I:=I₀) φ x
  let l := a * Real.exp (-d*φ x)
  have hl : 0 < l := by unfold l; positivity
  have hb : l ≤ Λ := by
    unfold l Λ
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h₀ hd.le])) ha.le
  have he : deriv (profilePhi a d) (W 0) = l := by
    rw [(profilePhi_derivatives a d hd).2.1]
    simp only [W,OrbitCenter.base_zero,l]
  have hW := (OrbitCenter.base_smooth hφ x).differentiable (by simp) 0
  have hξ : ξ = l • fderiv ℝ W 0 := by
    have h := ((profilePhi_smooth a d).differentiable (by simp) (W 0)).hasDerivAt
    rw [he] at h
    exact (h.comp_hasFDerivAt 0 hW.hasFDerivAt).fderiv
  have hf : fderiv ℝ W 0 = mvfderiv I₀ φ x :=
    ContinuousLinearMap.ext fun Y => (central_jet hφ x Y).1
  refine ⟨hb,?_⟩
  rw [hξ,hf]
  exact scaled_covector hl hb hg

end MAKH.Accel
