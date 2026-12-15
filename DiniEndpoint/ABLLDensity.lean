module
public import DiniEndpoint.ABLLTrace
public import DiniEndpoint.ABAUXRegime
/-! Density differences and the signed gradient at a comparison point. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold NNReal
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p N : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {u v w o F : M → ℝ} {f : ℝ → M → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B μ β ρ t L U Q : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

variable {x : M} {X z : TangentSpace 𝓘(ℝ,E) x} {m : ℝ} {hw : IsPositiveForm J ωg}
open OrbitCenter


variable (h : ComparisonPoint n hw o F u v w f Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hp : DiskParameters p κ A C B H D G L U Q)
include h hp

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem ComparisonPoint.radius_bounds : L^2*K*‖z‖^2 ≤ t ∧ ‖z‖ ≤ √t := by
  have hK := h.original.size
  have hL := hp.large
  have ht := h.positive
  have hβ := h.muPositive.trans_le h.majorant
  have h₁ : L^2*K*‖z‖^2 ≤ t := by
    apply le_of_mul_le_mul_right _ hβ
    calc
      _ = K*‖z‖^2*L^2*β := by ring
      _ ≤ K*ρ^2*L^2*β := by have := h.peak.interior; gcongr
      _ = t*μ := h.radiusEq
      _ ≤ _ := mul_le_mul_of_nonneg_left h.majorant ht.le
  have h₂ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) hL)
    (by linarith only [hK] : 1 ≤ K)
  exact ⟨h₁,(Real.le_sqrt (norm_nonneg _) ht.le).mpr
    ((le_mul_of_one_le_left (sq_nonneg _) h₂).trans h₁)⟩

omit [CompactSpace M] [ConnectedSpace M] in
theorem ComparisonPoint.density_horizontal :
    let a := fun y => f t y+(v y-u y)/t
    let b := fun y => f (2*t) y+(w y-v y)/(2*t)
    let y := riemannianExp I₀ M x z;
    -((5*B+3*D)*μ + (mvfderiv I₀ v x z-mvfderiv I₀ u x z)/t) ≤
      b y - a x - mvfderiv I₀ a x z := by
  intro a b y
  have hB := hp.regularizer
  have hμ := h.muPositive
  have ht := h.positive
  have ht' : t ∈ Ioc 0 T := ⟨ht,(by linarith only [ht,h.top])⟩
  have hf := h.reg.smooth t ht'
  have hz := (h.radius_bounds hp).2
  have hn (q : M) : ‖mvfderiv I₀ (f t) q‖ ≤ B*μ/√t := by
    rw [le_div_iff₀ (by positivity),mul_comm,h.cost]
    exact h.reg.gradient t ht' q
  have hl : LipschitzWith ⟨B*μ/√t,by positivity⟩ (f t) := by
    apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le (hf.of_le (by simp))
      (show (⟨B*μ/√t,by positivity⟩ : ℝ≥0) ≠ 0 from
        fun he => (show 0 < B*μ/√t by positivity).ne' (congrArg NNReal.toReal he))
    intro q Y
    rw [norm_tangentSpace_vectorSpace]
    exact ((mvfderiv I₀ (f t) q).le_opNorm Y).trans
      (mul_le_mul_of_nonneg_right (hn q) (norm_nonneg _))
  have h1 : |f t y-f t x| ≤ B*μ := by
    rw [← Real.dist_eq]
    apply (hl.dist_le_mul y x).trans
    rw [dist_comm]
    exact (mul_le_mul_of_nonneg_left ((dist_riemannianExp_le x z).trans hz)
      (show 0 ≤ B*μ/√t by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity))
  have h2 : |mvfderiv I₀ (f t) x z| ≤ B*μ := by
    exact ((mvfderiv I₀ (f t) x).le_opNorm _).trans
      ((mul_le_mul (hn x) hz (norm_nonneg _) (by positivity)).trans_eq (div_mul_cancel₀ _ (by positivity)))
  have h3 := h.reg.close t ht' y
  rw [← h.cost] at h3
  have h4 := (h.reg.close (2*t) ⟨by positivity,h.top⟩ y).trans
    (mul_le_mul_of_nonneg_left h.doubling (by positivity))
  have h5 : -(D*μ) ≤ (w y-v y)/(2*t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [(abs_le.mp (h.jets.close y)).2,(abs_le.mp (h.nextJets.close y)).1]
  have h6 : (v x-u x)/t ≤ 2*D*μ := by
    rw [div_le_iff₀ ht]
    linarith only [(abs_le.mp (h.jets.close x)).2,(abs_le.mp (h.priorJets.close x)).1]
  have h7 : mvfderiv I₀ a x z = mvfderiv I₀ (f t) x z +
      (mvfderiv I₀ v x z-mvfderiv I₀ u x z)/t := by
    have he : a = f t+t⁻¹ • (v-u) := by
      ext q
      simp only [a,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,div_eq_mul_inv]
      ring
    have hh : ContMDiff I₀ 𝓘(ℝ) ∞ (t⁻¹ • (v-u)) :=
      (contMDiff_const (c:=t⁻¹) (I':=𝓘(ℝ))).smul (h.jets.smooth.sub h.priorJets.smooth)
    rw [he,mvfderiv_add (hf.mdifferentiable (by simp) x) (hh.mdifferentiable (by simp) x),
      TauCeti.mvfderiv_const_smul_field,mvfderiv_sub (h.jets.smooth.mdifferentiable (by simp) x)
        (h.priorJets.smooth.mdifferentiable (by simp) x),_root_.add_apply,_root_.smul_apply,
        _root_.sub_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rw [h7]
  unfold a b
  linarith only [(abs_le.mp h1).1,(abs_le.mp h2).2,(abs_le.mp h3).2,(abs_le.mp h4).1,h5,h6]

end MAKH.AB.Auxiliary
