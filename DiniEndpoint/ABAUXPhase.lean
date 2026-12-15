module
public import DiniEndpoint.ABAUXPeak
public import TauCeti.Geometry.Manifold.Riemannian.Distance
/-!
# Phase variation on the comparison disk

We estimate the energy without differentiating the norm at a critical
point. The derivative of the energy contains just the Hessian paired
with the gradient.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold NNReal
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]
  {u v : M → ℝ} {P K κ A C H D β ρ : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

omit [IsRiemannianManifold 𝓘(ℝ,E) M] in
theorem energy_deriv (hf : ContMDiff I₀ 𝓘(ℝ) 2 u)
    (x : M) (X : TangentSpace I₀ x) :
    mvfderiv I₀ (fun z => ‖mgradient I₀ u z‖^2) x X =
      2*hessian I₀ u x X (mgradient I₀ u x) := by
  let _ : IsManifold I₀ (1+1) M := by rw [one_add_one_eq_two]; infer_instance
  have hg := (contMDiff_mgradient (n:=1) (by rwa [one_add_one_eq_two] :
    ContMDiff I₀ 𝓘(ℝ) (1+1) u) x).mdifferentiableAt (by simp)
  let V : (y : M) → TangentSpace I₀ y := fun _ => X
  have hd := (CovariantDerivative.isMetricCompatible_leviCivitaConnection I₀).mvfderiv_inner_eq
    V (σ:=mgradient I₀ u) (τ:=mgradient I₀ u) hg hg
  simp only [real_inner_self_eq_norm_sq,V] at hd
  rw [hd,hessian_def,real_inner_comm (mgradient I₀ u x),two_mul]

theorem energy_lipschitz (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v)
    (hP : 0 < P) (hK : 0 < K) (hH : 0 < H)
    (hgrad : ∀ y, ‖mvfderiv I₀ v y‖ ≤ 2*√P)
    (hh : ∀ y (X Y : TangentSpace I₀ y), |hessian I₀ v y X Y| ≤ H*K*‖X‖*‖Y‖) (x y : M) :
    |v y-v x| ≤ 2*√P*dist x y ∧
    |‖mvfderiv I₀ v y‖^2-‖mvfderiv I₀ v x‖^2| ≤ 4*H*K*√P*dist x y := by
  let _ : IsManifold I₀ (1+1) M := by rw [one_add_one_eq_two]; infer_instance
  have h1 : LipschitzWith ⟨2*√P,by positivity⟩ v := by
    apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le (hv.of_le (by simp))
      (show (⟨2*√P,by positivity⟩ : ℝ≥0) ≠ 0 from
        fun h => (show 0 < 2*√P by positivity).ne' (congrArg NNReal.toReal h))
    intro z X
    rw [norm_tangentSpace_vectorSpace]
    change ‖mvfderiv I₀ v z X‖ ≤ 2*√P*‖X‖
    exact ((mvfderiv I₀ v z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hgrad z) (norm_nonneg _))
  let e := fun z => ‖mgradient I₀ v z‖^2
  have h2 : LipschitzWith ⟨4*H*K*√P,by positivity⟩ e := by
    have he : ContMDiff I₀ 𝓘(ℝ) 1 e :=
      contMDiff_norm_sq_mgradient (n:=1) (hv.of_le (by simp))
    apply TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le he
      (show (⟨4*H*K*√P,by positivity⟩ : ℝ≥0) ≠ 0 from
        fun h => (show 0 < 4*H*K*√P by positivity).ne' (congrArg NNReal.toReal h))
    intro z X
    rw [norm_tangentSpace_vectorSpace]
    change ‖mvfderiv I₀ (fun z => ‖mgradient I₀ v z‖^2) z X‖ ≤ 4*H*K*√P*‖X‖
    rw [energy_deriv (hv.of_le (by simp)),Real.norm_eq_abs,abs_mul,abs_of_pos two_pos]
    have h := hh z X (mgradient I₀ v z)
    rw [norm_mgradient_eq_norm_mvfderiv] at h
    exact (mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_left (hgrad z) (by positivity))) zero_le_two).trans_eq (by ring)
  rw [dist_comm]
  constructor
  · rw [← Real.dist_eq]
    exact h1.dist_le_mul _ _
  · have hl := h2.dist_le_mul y x
    simp only [e,norm_mgradient_eq_norm_mvfderiv,Real.dist_eq] at hl
    exact hl

def phaseConstant (H D A C : ℝ) := 4*H+4*D+Real.exp (2*A*C)*A*(2+D)

theorem phase_gap (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v)
    (hP : 0 < P) (hK : P ≤ K) (hH : 0 < H) (hA : 0 ≤ A)
    (hk : κ ∈ Icc 0 1) (hr : 0 ≤ ρ) (hr' : K*ρ ≤ √P*β)
    (hgrad : ∀ y, ‖mvfderiv I₀ v y‖ ≤ 2*√P)
    (hh : ∀ y (X Y : TangentSpace I₀ y), |hessian I₀ v y X Y| ≤ H*K*‖X‖*‖Y‖)
    {x y : M} (hxy : dist x y ≤ ρ)
    (hu : |u x| ≤ C) (hv' : |v y| ≤ C) (hg : ‖mvfderiv I₀ u x‖ ≤ 2*√P)
    (hd : ‖mvfderiv I₀ v x-mvfderiv I₀ u x‖ ≤ D*√P*β) (hf : |v x-u x| ≤ D*β) :
    |phase E P κ A C v y - phase E P κ A C u x| ≤ phaseConstant H D A C * β := by
  have hK' := hP.trans_le hK
  have hps := Real.sqrt_pos.mpr hP
  have hsq := Real.sq_sqrt hP.le
  obtain ⟨h₁,h₂⟩ := energy_lipschitz hv hP hK' hH hgrad hh x y
  have hρ : √P*dist x y ≤ β := by
    apply (mul_le_mul_iff_right₀ hps).mp
    rw [← mul_assoc,← sq,hsq]
    exact (mul_le_mul_of_nonneg_left hxy hP.le).trans
      ((mul_le_mul_of_nonneg_right hK hr).trans hr')
  have hV : |v y-u x| ≤ (2+D)*β := by
    refine (abs_sub_le _ (v x) _).trans ?_
    linarith only [h₁,hf,hρ]
  have hq : |‖mvfderiv I₀ v x‖^2 - ‖mvfderiv I₀ u x‖^2| ≤ 4*D*P*β := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg (mvfderiv I₀ v x)) (norm_nonneg (mvfderiv I₀ u x)))]
    refine (mul_le_mul (add_le_add (hgrad x) hg) ((abs_norm_sub_norm_le (mvfderiv I₀ v x) (mvfderiv I₀ u x)).trans hd)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    have he := congrArg (fun z => 4*D*z*β) hsq
    linarith only [he]
  have hq' : |‖mvfderiv I₀ v y‖^2-‖mvfderiv I₀ u x‖^2| ≤ (4*H+4*D)*P*β := by
    refine (abs_sub_le _ (‖mvfderiv I₀ v x‖^2) _).trans ?_
    have h3 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hxy hK'.le).trans hr') (show 0 ≤ 4*H*√P by positivity)
    have h4 := congrArg (fun r => 4*H*r*β) hsq
    linarith only [h₂,hq,h3,h4]
  have hlin : |κ*‖mvfderiv I₀ v y‖^2/P - κ*‖mvfderiv I₀ u x‖^2/P| ≤ (4*H+4*D)*β := by
    rw [← sub_div,← mul_sub,abs_div,abs_of_pos hP,abs_mul,abs_of_nonneg hk.1,div_le_iff₀ hP]
    exact ((mul_le_of_le_one_left (abs_nonneg _) hk.2).trans hq').trans_eq (by ring)
  have hex := exp_bound (B:=2*A*C)
    (show A*(C-v y) ≤ 2*A*C by nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hv').1 hA])
    (show A*(C-u x) ≤ 2*A*C by nlinarith only [mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hA])
  rw [← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_nonneg hA,abs_sub_comm (u x)] at hex
  unfold phase phaseConstant
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add hlin
    (hex.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hV hA) (Real.exp_pos _).le))).trans_eq (by ring))

end MAKH.AB.Auxiliary
