module
public import DiniEndpoint.ABCap
/-! Uniform mixed and fibre estimates on the comparison disk. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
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

variable {R₁ R₂ Z δ : ℝ} {e : Frame (I:=𝓘(ℝ,E)) x}
  {s : TangentSpace 𝓘(ℝ,E) x → ℝ}
  {T₀ : TangentSpace 𝓘(ℝ,E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (riemannianExp 𝓘(ℝ,E) M x z)}
  {Y : TangentSpace 𝓘(ℝ,E) x}

def mixCost (R₁ R₂ D G H L A C : ℝ) :=
  R₁*(2*D+(2+G)*(1+R₂)) + R₂*(H+L^3) + H*phaseConstant G 0 A C

def fibreCost (R₁ G H L U : ℝ) := R₁*(2+G) + 16*H*L*U + L^3

theorem JetBound.full (hv : JetBound E o v P K C D G t μ)
    (hP : 1 ≤ P) (hPK : P ≤ K) (hG : 0 < G) :
    MAKH.AB.JetBound (E:=E) v ((2+G)*K) := by
  have hK : 0 < K := by linarith
  have h₁ := (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩ : √P ≤ P)
  intro y
  refine ⟨(hv.grad y).trans (by nlinarith),?_⟩
  intro a b
  apply ((hessianSup_le_iff hv.smooth (mul_nonneg hG.le hK.le)).mp hv.hess y a b).trans
  gcongr
  linarith

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem JetBound.sub (hv : JetBound E o v P K C D G t μ)
    (hw' : JetBound E o w P K C D G t μ) (x : M) :
    ‖mvfderiv I₀ (v-w) x‖ ≤ 2*D*√(K*t*μ) := by
  rw [mvfderiv_sub (hv.smooth.mdifferentiable (by simp) x)
    (hw'.smooth.mdifferentiable (by simp) x)]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (mvfderiv I₀ o x) _).trans
    (by rw [norm_sub_rev (mvfderiv I₀ o x)]; linarith [hv.difference x,hw'.difference x])

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem ComparisonPoint.scales
    (h : ComparisonPoint n hw o F u v w f Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hp : DiskParameters p κ A C B H D G L U Q) :
    K*‖z‖ ≤ √P*β ∧ ‖z‖ ≤ β ∧ √(K*t*μ) ≤ K*β := by
  have hP := h.original.positive
  have hPK := h.original.order
  have hK : 0 < K := by linarith
  have hb := h.muPositive.trans_le h.majorant
  obtain ⟨hr,he⟩ := radius_comparison (by linarith) hK hp.large hb h.unitCost h.radius
    h.radiusEq h.cube
  have hz := (mul_le_mul_of_nonneg_left h.peak.interior.le hK.le).trans hr
  have ha := mul_le_mul_of_nonneg_right (((Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩ : √P ≤ P)).trans hPK) hb.le
  exact ⟨hz,(mul_le_mul_iff_right₀ hK).mp (hz.trans ha),he.trans ha⟩

theorem ComparisonPoint.entries
    (h : ComparisonPoint n hw o F u v w f Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hp : DiskParameters p κ A C B H D G L U Q)
    (hδ : 0 < δ) (hf : SmoothFrame (I:=I₀) (x:=x) δ e)
    (hs : supports (I:=I₀) (x:=x) p K v (phase E P κ A C v) X s)
    (hg : TiltControl (E:=E) x e z T₀ R₁)
    (h₁ : 0 ≤ R₁) (h₂ : 0 ≤ R₂) (hY : ‖Y‖ ≤ R₂*‖z‖)
    (hm : mixCost R₁ R₂ D G H L A C ≤ Z) (hf' : fibreCost R₁ G H L U ≤ Z) :
    let c := fun y => cap p (maximum E p K P κ A C v) (phase E P κ A C v y)
    let q := peakForm (E:=E) (x:=x) K L t β v w c e s z
    let d := hessian I₀ v x X X / K -
      hessian I₀ w (riemannianExp I₀ M x z) (T₀ X) (T₀ X) / K
    d - Z*β ≤ q (X,Y) (0,X) ∧ q (0,X) (0,X) ≤ d + Z*β := by
  let m := maximum E p K P κ A C v
  have hP := h.original.positive
  have hPK := h.original.order
  have hK : 0 < K := by linarith
  have hP₀ : 0 < P := by linarith
  have hG := hp.hessian
  have hL : 0 < L := by linarith [hp.large]
  have hD : 0 ≤ D := by linarith [hp.regularizer,hp.jets,hp.height]
  have hH : 1 ≤ H := by linarith [hp.height]
  have hb := h.muPositive.trans_le h.majorant
  obtain ⟨hz₁,hz,he⟩ := h.scales hp
  have h₀ : 0 ≤ m := by unfold m; linarith only [h.active]
  have hc := cap_smooth h.jets.smooth P κ A C m p
  refine h.peak.entries h.jets.smooth h.nextJets.smooth hc hK h.positive hL hδ hf hs
    (h.nextJets.full hP hPK hG) (by positivity) hg Y ?_ ?_
  · have hY' := hY.trans (mul_le_mul_of_nonneg_left hz h₂)
    have hd := (h.jets.sub h.nextJets x).trans (mul_le_mul_of_nonneg_left he (by positivity))
    have hc₁ := cap_size hp.exponent hH h₀ h.bound (phase_pos (E:=E) hP₀ hp.kappa.1 A C v x).le
    have hc₂ := h.jets.cap_cost hP₀ hPK hG hp.kappa hp.amplitude hp.exponent hH h₀ h.bound hz₁
    apply le_trans _ (mul_le_mul_of_nonneg_right hm hb.le)
    unfold mixCost penaltyAt
    have hb' : |L^3*β| ≤ L^3 := by
      rw [abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) h.unitCost
    calc
      _ ≤ R₁*(2*D*(K*β)+(2+G)*K*(β + R₂*β))/K +
          R₂*β*(H + L^3) + H*phaseConstant G 0 A C*β := by
        refine add_le_add (add_le_add ?_ ?_) hc₂
        · gcongr
        · exact mul_le_mul hY' ((abs_add_le _ _).trans (add_le_add hc₁ hb'))
            (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  · apply le_trans _ (mul_le_mul_of_nonneg_right hf' hb.le)
    have hh := mul_le_mul_of_nonneg_left hz (show 0 ≤ R₁*(2+G) by positivity)
    rw [show R₁*((2+G)*K)*‖z‖/K = R₁*(2+G)*‖z‖ by field_simp]
    unfold penaltyAt fibreCost
    linarith only [h.penalty,hh]

end MAKH.AB.Auxiliary
