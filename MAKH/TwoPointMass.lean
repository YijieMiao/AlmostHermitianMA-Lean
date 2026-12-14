module

public import MAKH.TwoPointTrace
public import MAKH.TwoPointFlux

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
local notation "μ₀" => riemannianVolume I₀ M

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [ConnectedSpace M]
open MAKH.AH MAKH.Intrinsic MAKH.CTW
variable {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}

private theorem power_bound {m : ℕ} (hm : 0 < m) {V B r a : ℝ} (_hv : 0 ≤ V)
    (hb : 0 ≤ B) (hr : 0 < r) (ha : a ≤ V*(2*r)^m) :
    a*(B/r) ≤ (V*2^m*B)*r^(m-1) := by
  apply (mul_le_mul_of_nonneg_right ha (div_nonneg hb hr.le)).trans_eq
  rw [mul_pow,show r^m = r^(m-1)*r by rw [← pow_succ,Nat.sub_add_cancel hm]]
  field_simp

set_option maxHeartbeats 1200000 in
/-- The estimate is obtained via a continuous pointwise majorant. This
stronger bound is valid even for an upper integral of the trace. -/
theorem ball_majorant (hchart : Mollify.ChartDistance E M) (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ (p : M) (X Y : TangentSpace I₀ p),
      atCenter χ p X (inFrame J p (chartAt E p p) Y) = ⟪X,Y⟫) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ L) →
      ∃ g : M → ℝ, Continuous g ∧ (∃ f, Canonical n hχ φ f ∧ Continuous f) ∧
        (∀ τ : M → ℝ, TraceDensity n hw hχ φ τ → ∀ y, 0 ≤ τ y ∧ τ y ≤ g y) ∧
        ∀ x : M, ∀ r : ℝ, 0 < r → r ≤ R →
          (∫ y in ball x r, g y ∂μ₀) ≤ C*r^(2*n-1) := by
  have : IsContMDiffRiemannianBundle I₀ 1 E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.of_le (n:=∞) (by simp)
  have : IsManifold I₀ (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  obtain ⟨K,hK,hk⟩ := smooth_cutoffs hchart
  obtain ⟨V,S,hV,hS,hv⟩ := volume_growth hchart
  obtain ⟨A,hA,ha⟩ := trace_majorant hd hj hw hχ
  obtain ⟨W,hW,he⟩ := continuous_trace_drift hd hj hχ hg
  have hnorm : Continuous fun x => ‖W x‖ := by
    have h := Continuous.inner_bundle (F:=E) (E:=fun x : M => TangentSpace I₀ x)
      (b:=id) hW hW
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hnorm.continuousOn
  let B := ‖W p‖
  have hB : 0 ≤ B := norm_nonneg _
  refine ⟨V*2^(2*n)*(A+L*B+K*L),min 1 (S/2),by positivity,by positivity,?_⟩
  intro φ F b hs hgrad
  obtain ⟨f,hf⟩ := (exists_unique_canonical hd hj hχ φ).exists
  have hid := he φ f hs.1 hf
  have hc : Continuous f := by
    have h₁ := continuous_laplaceBeltrami hs.1
    have h₂ := Continuous.inner_bundle (F:=E) (E:=fun x : M => TangentSpace I₀ x)
      (b:=id) (contMDiff_mgradient (n:=1)
        (by rw [one_add_one_eq_two]; exact hs.1 : ContMDiff I₀ 𝓘(ℝ) (1+1) φ)).continuous hW
    refine ((h₁.add h₂).div_const 2).congr (fun x => ?_)
    change (_ + _)/2 = f x
    rw [← hid];ring
  have hw' (x : M) := (mgradient_norm_le φ x).trans (hgrad x)
  refine ⟨fun y => A+f y,continuous_const.add hc,⟨f,hf,hc⟩,fun τ ht => ha hs ht hf,?_⟩
  obtain ⟨τ,ht⟩ := (trace_exists hd hj hw hχ φ).exists
  have hpos (y : M) := (ha hs ht hf y).1.trans (ha hs ht hf y).2
  have he' (y : M) : 2*f y ≤ laplaceBeltrami I₀ φ y + L*B := by
    rw [hid]
    exact add_le_add le_rfl ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hw' y) (hp (mem_univ y)) (norm_nonneg _) hL)))
  intro x r hr hr'
  obtain ⟨ζ,hζ,hb,h₁,h₂,hz⟩ := hk x r hr
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr'
  apply (cutoff_flux hA hL hB hK x hr hr₁ hs.1 hc hpos hw' he' hζ hb h₁ h₂ hz).trans
  have hv' := hv x (2*r) (by positivity) (by linarith only [hr₂])
  rw [hd] at hv'
  exact power_bound (by positivity) hV (by positivity) hr hv'

end MAKH.TwoPoint
