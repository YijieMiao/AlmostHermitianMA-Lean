module
public import DiniEndpoint.ABAUXPhase
/-!
# From the score bound to a uniform estimate at adjacent scales

The cap controls only the upper Hessian. Interpolation on a geodesic
first gives a gradient estimate. Positivity supplies the opposite bound.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [Nonempty M]
  [NeZero (finrank ℝ E)]
  {n p : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {o u v F : M → ℝ} {P K κ A C H D t μ β ρ L : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

structure JetBound (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (o v : M → ℝ) (P K C D H t μ : ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ v
  value : ∀ x, |v x| ≤ C
  grad : ∀ x, ‖mvfderiv 𝓘(ℝ,E) v x‖ ≤ 2*√P
  hess : hessianSup (E:=E) v ≤ H*K
  close : ∀ x, |v x-o x| ≤ D*t*μ
  difference : ∀ x, ‖mvfderiv 𝓘(ℝ,E) v x - mvfderiv 𝓘(ℝ,E) o x‖ ≤ D*√(K*t*μ)

omit [NeZero (finrank ℝ E)] in
theorem interpolate (ho : ContMDiff I₀ 𝓘(ℝ) ∞ o) (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v)
    (hK : 0 < K) (ht : 0 < t) (hμ : 0 < μ) (hH : 0 ≤ H) (hD : 0 ≤ D)
    (h0 : hessianSup (E:=E) o ≤ H*K)
    (hhi : ∀ y (X : TangentSpace I₀ y), hessian I₀ v y X X ≤ H*K*‖X‖^2)
    (hc : ∀ x, |v x-o x| ≤ D*t*μ) (x : M) :
    ‖mvfderiv I₀ v x-mvfderiv I₀ o x‖ ≤ (2*D+H)*√(K*t*μ) := by
  have hlo (y) (Z : TangentSpace I₀ y) : -(H*K*‖Z‖^2) ≤ hessian I₀ o y Z Z := by
    have hh := (hessianSup_le_iff ho (mul_nonneg hH hK.le)).mp h0 y Z Z
    rw [sq,← mul_assoc]
    exact (abs_le.mp hh).1
  have hpos : 0 < √(K*t*μ)/K := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro X hX
  rw [Real.norm_eq_abs,_root_.sub_apply]
  refine (gradient_test hv ho hc hhi hlo hpos X hX).trans_eq ?_
  have hx := Real.sqrt_pos.mpr (show 0 < K*t*μ by positivity)
  field_simp
  rw [Real.sq_sqrt (show 0 ≤ t*μ*K by positivity)]
  ring

/-- The drift constant R depends only on the fixed metric and almost
complex structure. All three adjacent solutions may use the same constants. -/
theorem jet_from_maximum (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (p : ℕ) (o v F : M → ℝ) (P K κ A C D H t μ : ℝ),
      ContMDiff I₀ 𝓘(ℝ) ∞ o → LogVolume n hw v F →
      0 < p → 1 ≤ P → P ≤ K → 0 ≤ κ → 1 ≤ H → 0 ≤ D → 0 < t → 0 < μ →
      (∀ x, |o x| ≤ C-1) → (∀ x, ‖mvfderiv I₀ o x‖ ≤ √P) →
      hessianSup (E:=E) o ≤ H*K → maximum E p K P κ A C v ≤ H →
      (∀ x, |v x-o x| ≤ D*t*μ) → D*t*μ ≤ 1 → (2*D+H)*√(K*t*μ) ≤ √P →
      JetBound E o v P K C (2*D+H) (H+2+2*R) t μ := by
  obtain ⟨R,hR,hb⟩ := top_controls_hessian (n:=n) hJ hw hg
  refine ⟨R,hR,?_⟩
  intro p o v F P K κ A C D H t μ ho hv hp hP hK hk hH hD ht hμ ho' hg' h0 hm hc h1 h2
  have hP' := zero_lt_one.trans_le hP
  have hK' := hP'.trans_le hK
  have hhi := upper_from_score (A:=A) (C:=C) (v:=v) hp hK' hP' hk hH
    (fun y X hX => ((max_attained hv.1 p K P κ A C).2.1 y X hX).trans hm)
  have hd := interpolate ho hv.1 hK' ht hμ (zero_le_one.trans hH) hD h0 hhi hc
  have hgrad (x) : ‖mvfderiv I₀ v x‖ ≤ 2*√P := by
    have h := norm_sub_norm_le (mvfderiv I₀ v x) (mvfderiv I₀ o x)
    linarith only [h,hd x,h2,hg' x]
  refine ⟨hv.1,?_,hgrad,?_,?_,hd⟩
  · intro x
    have h := abs_sub_le (v x) (o x) 0
    rw [sub_zero,sub_zero] at h
    linarith only [h,hc x,h1,ho' x]
  · obtain ⟨x,X,hX,he⟩ := (top_attained hv.1).1
    have hh := hhi x X
    rw [hX,one_pow,mul_one,he] at hh
    have hsq := (show √P ≤ P from Real.sqrt_le_iff.mpr ⟨hP'.le,by nlinarith only [hP]⟩).trans hK
    linarith only [hb v F _ hv (by positivity) hgrad,hh,hP.trans hK,
      mul_le_mul_of_nonneg_right hsq hR]
  · intro x
    exact (hc x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hD,hH]) ht.le) hμ.le)

theorem radius_comparison (hP : 0 < P) (hK : 0 < K) (hL : 1 ≤ L)
    (hb : 0 < β) (hb' : β ≤ 1) (hr : 0 < ρ)
    (he : K*ρ^2*L^2*β = t*μ) (h3 : K*t*μ ≤ P*β^3) :
    K*ρ ≤ √P*β ∧ √(K*t*μ) ≤ √P*β := by
  have hs : (√P*β)^2 = P*β^2 := by rw [mul_pow,Real.sq_sqrt hP.le]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [hs]
    apply (mul_le_mul_iff_left₀ hb).mp
    calc
      _ ≤ (K*ρ)^2*β*L^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL)
      _ = K*(K*ρ^2*L^2*β) := by ring
      _ = K*t*μ := by rw [he,mul_assoc]
      _ ≤ _ := h3.trans_eq (by ring)
  · exact Real.sqrt_le_iff.mpr ⟨by positivity,h3.trans (hs.symm ▸
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le hb' (by decide : 2 ≤ 3)) hP.le))⟩

omit [NeZero (finrank ℝ E)] in
theorem JetBound.gap (hv : JetBound E o v P K C D H t μ)
    (hu : JetBound E o u P K C D H t μ)
    (hP : 0 < P) (hK : P ≤ K) (hH : 0 < H) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hk : κ ∈ Icc 0 1) (ht : t ≤ 1) (hm : μ ≤ β) (hμ : 0 ≤ μ)
    (hr : 0 ≤ ρ) (hr' : K*ρ ≤ √P*β) (h₁ : √(K*t*μ) ≤ √P*β)
    {x y : M} (hxy : dist x y ≤ ρ) :
    |phase E P κ A C v y-phase E P κ A C u x| ≤ phaseConstant H (2*D) A C * β := by
  refine phase_gap hv.smooth hP hK hH hA hk hr hr' hv.grad
    ((hessianSup_le_iff hv.smooth (mul_nonneg hH.le (hP.trans_le hK).le)).mp hv.hess)
    hxy (hu.value _) (hv.value _) (hu.grad _) ?_ ?_
  · have h := norm_sub_le_norm_sub_add_norm_sub (mvfderiv I₀ v x)
      (mvfderiv I₀ o x) (mvfderiv I₀ u x)
    rw [norm_sub_rev (mvfderiv I₀ o x)] at h
    exact (h.trans (add_le_add (hv.difference _) (hu.difference _))).trans
      ((add_le_add (mul_le_mul_of_nonneg_left h₁ hD)
        (mul_le_mul_of_nonneg_left h₁ hD)).trans_eq (by ring))
  · have h := abs_sub_le (v x) (o x) (u x)
    rw [abs_sub_comm (o x)] at h
    have h' := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hμ ht).trans hm) hD
    linarith only [h,h',hv.close x,hu.close x]

end MAKH.AB.Auxiliary
