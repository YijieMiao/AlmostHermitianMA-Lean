module
public import MAKH.MaxBaseMetric

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold MeasureTheory Filter Topology Set Metric
open scoped Real InnerProductSpace ContDiff Manifold Classical
namespace MAKH.Profile
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]

variable {φ W : M → ℝ} {K L C D A ρ : ℝ}

/-- A weight-dependent radius is enough for the comparison of the weight.
The radius does not depend on the derivative bounds of the particular potential. -/
theorem weight_radius (hW : Continuous W) (hw : ∀ y, 0 < W y) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ ≤ r → W (riemannianExp I M x v) ≤ 2 * W x := by
  rcases isEmpty_or_nonempty M with h|h
  · exact ⟨1,zero_lt_one,fun x => isEmptyElim x⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMinOn univ_nonempty hW.continuousOn
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hW)
    _ (hw p)
  refine ⟨r/2,half_pos hr,?_⟩
  intro x v hv
  have he := h ((dist_riemannianExp_le (I:=I) x v).trans_lt (hv.trans_lt (half_lt_self hr)))
  rw [Real.dist_eq] at he
  have hm : W p ≤ W x := hp (mem_univ _)
  linarith only [hm,(abs_lt.mp he).1]

set_option maxHeartbeats 1200000 in
/-- Control of negative eigenvalues by the Hessian bound on paired unit
vectors. The hypothesis here is the lower bound on the paired Hessian,
before any weight normalization. -/
theorem center_hess_bound (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hW : ContMDiff I 𝓘(ℝ) ∞ W) (hw : ∀ y, 0 < W y)
    (hpeak : IsGreatest (tangentPeaks (I:=I) φ W) K)
    (hK : 0 < K) (hA : 0 ≤ A) (hk : ∀ y, 1 ≤ K * W y)
    (hpair : ∀ (x : M) (X : TangentSpace I x), ‖X‖ = 1 →
      ∃ Y : TangentSpace I x, ‖Y‖ = 1 ∧ -A ≤ hessian I φ x X X + hessian I φ x Y Y)
    (x : M) :
    ‖Jet.d2 (tangentPotential I φ W x) 0‖ ≤ (2*(1+A))*K := by
  let u := tangentPotential I φ W x
  let T := Jet.d2 u 0
  have ht (X : TangentSpace I x) (hx : ‖X‖ = 1) : T X X ≤ K :=
    hpeak.2 (show T X X ∈ tangentPeaks (I:=I) φ W from ⟨x,X,hx,rfl⟩)
  have hl (X : TangentSpace I x) (hx : ‖X‖ = 1) : |T X X| ≤ (1+A)*K := by
    obtain ⟨Y,hy,ha⟩ := hpair x X hx
    have hh : -A*K ≤ T X X + T Y Y := by
      change -A*K ≤ Jet.d2 (tangentPotential I φ W x) 0 X X +
        Jet.d2 (tangentPotential I φ W x) 0 Y Y
      rw [(normal_jet hφ hW hw x X).2,(normal_jet hφ hW hw x Y).2,←add_div,
        le_div_iff₀ (hw x)]
      linarith only [mul_le_mul_of_nonneg_left (hk x) hA,ha]
    exact abs_le.mpr ⟨by linarith only [hh,ht Y hy],
      by linarith only [ht X hx,mul_nonneg hA hK.le]⟩
  have hs : ∀ a b, T a b = T b a :=
    ((tangent_smooth hφ hW hw x).contDiffAt).isSymmSndFDerivAt (by simp)
  rw [mul_assoc 2]
  refine Jet.bilinear_bound (by positivity) hs ?_
  intro v hv
  by_cases he : v = 0
  · simpa [he] using (show 0 ≤ (1+A)*K by positivity)
  let w := ‖v‖⁻¹ • v
  have hw' : ‖w‖ = 1 := by simp [w,norm_smul,he]
  have he' : T v v = ‖v‖^2 * T w w := by
    conv_lhs =>
      rw [show v = ‖v‖ • w from (smul_inv_smul₀ (norm_ne_zero_iff.mpr he) _).symm]
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,sq,mul_assoc]
  rw [he',abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) hv)).trans
    (hl w hw')

end MAKH.Profile
