module

public import MAKH.MaxBasePaper

@[expose] public section
noncomputable section
open MeasureTheory TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [ConnectedSpace M] [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

/-- Primitive of the logarithmic weight derivative used in MA §3. -/
def profilePhi (a b s : ℝ) := a / b * (1 - Real.exp (-b*s))

theorem profilePhi_smooth (a b : ℝ) : ContDiff ℝ ∞ (profilePhi a b) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id).exp)

theorem profilePhi_derivatives (a b : ℝ) (hb : 0 < b) :
    profilePhi a b 0 = 0 ∧
      deriv (profilePhi a b) = (fun s => a * Real.exp (-b*s)) ∧
      ∀ s, deriv (deriv (profilePhi a b)) s = -b * deriv (profilePhi a b) s := by
  have hd : deriv (profilePhi a b) = (fun s => a * Real.exp (-b*s)) := by
    funext s
    have h := (((hasDerivAt_id' s).const_mul (-b)).exp.const_sub 1).const_mul (a/b)
    rw [show deriv (profilePhi a b) s = _ from h.deriv]
    field_simp
  refine ⟨by simp [profilePhi],hd,?_⟩
  intro s
  rw [hd]
  have h := (((hasDerivAt_id' s).const_mul (-b)).exp).const_mul a
  rw [h.deriv]
  ring

theorem profile_weight_interval (a b C s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hs : -C ≤ s) (hs' : s ≤ 0) :
    Real.exp (-(a/b)*(Real.exp (b*C)-1)) ≤ Real.exp (profilePhi a b s) ∧
      Real.exp (profilePhi a b s) ≤ 1 := by
  constructor
  · rw [show -(a/b)*(Real.exp (b*C)-1) = a/b*(1-Real.exp (b*C)) by ring]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (Real.exp_le_exp.mpr (by nlinarith)) _) (div_nonneg ha.le hb.le))
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg ha.le hb.le) (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by nlinarith))))

set_option maxHeartbeats 3000000 in
/-- **MA Lemma 3.1**. The real Hessian and numerator are the original ones.
The chosen gauge dominates √(Ω(t)+t), and the constants B and C precede
both parameters of the weight. All constants are independent of the higher
derivatives of the densities and solutions. -/
theorem lemma_3_1 (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (A : ℝ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧ (∀ t, 0 < t → 0 < θ t) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧
      (fun t => √(Ω t + t)) =o[𝓝[>] 0] θ ∧
      Tendsto (fun r => r * deriv θ r) (𝓝[>] 0) (𝓝 0) ∧
    ∀ a₀ b₁ : ℝ, 0 < a₀ → 0 < b₁ →
    ∃ ρ L k : ℝ, 0 < ρ ∧ 0 ≤ L ∧ 0 < k ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      let W := fun x => Real.exp (profilePhi a₀ b₁ (φ x))
      let K := sSup (hessianValues (I:=I₀) φ W)
      let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
      IsGreatest (hessianValues (I:=I₀) φ W) K ∧
      (k ≤ K → K/2 < m ∧ m ≤ C*K ∧ IsGreatest (paperValues (I:=I₀) φ W θ B ρ) m ∧
        ∀ x (u : ℝ → TangentSpace I₀ x), AEStronglyMeasurable u intervalLaw →
        (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
        0 < cost intervalLaw id B u → paperRatio (I:=I₀) φ W θ B x u = m →
        let r := √(cost intervalLaw id B u)
        r ≤ 4*L/K ∧ ∃ g : ℝ → TangentSpace I₀ x, g =ᵐ[intervalLaw] u ∧
          ∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
            ‖g t‖ ≤ 2 * r / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * r / √(1/3)) := by
  obtain ⟨B,C,hB,hC,hp⟩ := dini_profile hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ
    (dini_half_implies_one hR hm hΩ₀ hD) A
  obtain ⟨hm',hl',hi'⟩ := (scale_inputs hR hm hΩ₀).2 hD
  obtain ⟨θ,hs,hmon,hpos,hi,hl,ht,hgain,_⟩ := scale_lemma hR hm' hl' hi'
  refine ⟨B,2*C,hB,by positivity,θ,hs,hmon,hpos,hi,hl,ht,?_⟩
  intro a₀ b₁ _ _
  obtain ⟨ρ,L,k,hρ,hL,hk,hf⟩ := hp θ _ (half_pos hR) hs.continuousOn (hmon.monotoneOn _)
    (fun t h => (hpos t h.1).le) hi hgain (profilePhi a₀ b₁) (profilePhi_smooth _ _)
  refine ⟨ρ,L,k,hρ,hL,hk,?_⟩
  intro φ F b hu hφ hF hmod W K m
  have hW : ContMDiff I₀ 𝓘(ℝ) ∞ W := (profilePhi_smooth a₀ b₁).exp.contMDiff.comp hφ
  have hw' (x) : 0 < W x := Real.exp_pos _
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨q,hq⟩ := tangent_peak_exists hφ hW hw'
  have hval := hessianValues_eq hφ hW hw'
  have hK : IsGreatest (tangentPeaks (I:=I₀) φ W) K := by
    unfold K
    rw [hval,hq.csSup_eq]
    exact hq
  refine ⟨by rwa [hval],?_⟩
  intro hlarge
  exact paper_profile hφ (hf φ F b K hu hφ hF hmod hK hlarge)

end MAKH.Profile
