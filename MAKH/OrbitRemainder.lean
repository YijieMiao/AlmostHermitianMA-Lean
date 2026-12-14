module

public import MAKH.OrbitThreshold
public import MAKH.ProfileScale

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

open MAKH.TwoPoint


set_option maxHeartbeats 3800000 in
/-- Final averaging and contradiction of §3.4. The hypothesis still to
be obtained from the paired geometry and the variance estimate is stated
only at the smooth representatives of maximizing profiles. It is the
pointwise upper estimate before integration, not a bound on any Hessian. -/
theorem bound_of_radial_remainder (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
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
    ∀ a d : ℝ, 0 < a → 0 < d → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ D δ k : ℝ, 0 ≤ D → 0 < δ → ∃ T : ℝ, 0 < T ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      let W := fun x => Real.exp (profilePhi a d (φ x))
      let K := sSup (hessianValues (I:=I₀) φ W)
      let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
      (k < K → K/2 < m → m ≤ C*K → IsGreatest (paperValues (I:=I₀) φ W θ B ρ) m →
        ∀ x (u : ℝ → TangentSpace I₀ x), AEStronglyMeasurable u intervalLaw →
        (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
        0 < cost intervalLaw id B u → paperRatio (I:=I₀) φ W θ B x u = m →
        let r := √(cost intervalLaw id B u)
        let U := fun v => φ (riemannianExp I₀ M x v)
        let L := ((∫ t, U (u t) ∂intervalLaw) - U 0) / r^2
        r < δ → ∀ g : ℝ → TangentSpace I₀ x, g =ᵐ[intervalLaw] u →
        (∀ t ∈ Icc (-1 : ℝ) 1, ContDiffAt ℝ ∞ g t ∧
          ‖g t‖ ≤ 2 * r / √(1/3) ∧ ‖deriv g t‖ ≤ 2 * r / √(1/3)) →
        ∃ ℓ : TangentSpace I₀ x, ∀ᵐ z ∂intervalLaw,
          U (g z) - U 0 - inner ℝ ℓ (g z) - (2-θ r)*L/2 * ‖g z‖^2 ≤
            D * (L*r^2) * √(Ω r+r)) →
      hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T := by
  obtain ⟨B,C,hB,hC,θ,hs,hmon,hp,hi,ho,ht,hall⟩ :=
    orbit_alternative hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD A
  obtain ⟨η,hη,_,hwindow⟩ := gauge_slope_window (half_pos hR) (hmon.monotoneOn _)
    (fun r hr => (hp r hr.1).le) hi
  refine ⟨B,C,hB,hC,θ,hs,hmon,hp,hi,ho,ht,?_⟩
  intro a d ha hdp
  obtain ⟨ρ,hρ,hpeak⟩ := hall a d ha hdp
  refine ⟨ρ,hρ,?_⟩
  intro D δ k hD' hδ
  obtain ⟨T,hT,halt⟩ := hpeak (2*D) (min δ η) (max k 0) (by positivity) (lt_min hδ hη)
  refine ⟨T,hT,?_⟩
  intro φ F b hu hφ hF hmod W K m hrem
  rcases halt φ F b hu hφ hF hmod with h|⟨hK,hlo,hhi,hatt,hall'⟩
  · exact h
  exfalso
  obtain ⟨hk,hK'⟩ := max_lt_iff.mp hK
  obtain ⟨x,u,hme,hz,hbd,hcost,he⟩ := hatt.1
  let r := √(cost intervalLaw id B u)
  let U := fun v => φ (riemannianExp I₀ M x v)
  let L := ((∫ t, U (u t) ∂intervalLaw) - U 0) / r^2
  obtain ⟨hr,hr',hgap,g,hgu,hg'⟩ := hall' x u hme hz hbd hcost he
  obtain ⟨hrδ,hrη⟩ := lt_min_iff.mp hr'
  obtain ⟨ℓ,hℓ⟩ := hrem hk hlo hhi hatt x u hme hz hbd hcost he hrδ g hgu hg'
  have hU : Continuous U := by
    have hj' := (tangent_smooth hφ (contMDiff_const (c:=(1:ℝ))) (fun _ => zero_lt_one) x).continuous
    convert hj'.add (continuous_const (y:=φ x)) using 1
    funext v
    simp [U,tangentPotential]
  have hP : 0 < W x * penalty θ (cost intervalLaw id B u) :=
    mul_pos (Real.exp_pos _) (mul_pos hcost (Real.exp_pos _))
  have hm' : 0 < m := (half_pos hK').trans hlo
  have hnum : 0 < (∫ t, U (u t) ∂intervalLaw) - U 0 := by
    have hh : 0 < paperRatio (I:=I₀) φ W θ B x u := by rw [he]; exact hm'
    rw [paperRatio,lt_div_iff₀ hP,zero_mul] at hh
    simpa only [U,riemannianExp_zero] using hh
  have hL : 0 < L := div_pos hnum (pow_pos hr 2)
  have hpr : 0 < 2 - θ r := by linarith only [(hwindow r ⟨hr,hrη.le⟩).1]
  have hres : ∀ᵐ z ∂intervalLaw,
      U (u z) - U 0 - inner ℝ ℓ (u z) - (2-θ r)*L/2 * ‖u z‖^2 ≤ D * (L*r^2) * √(Ω r+r) := by
    filter_upwards [hgu,hℓ] with z hz' hh
    rw [← hz']
    exact hh
  have hsq : cost intervalLaw id B u = r^2 := (Real.sq_sqrt hcost.le).symm
  have hEq : (∫ t, U (u t) ∂intervalLaw) - U 0 = L*r^2 :=
    (div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')).symm
  have hcontra := average_residual hpr hL hB.le hr (MemLp.of_bound hme ρ hbd) hz
    (profile_integrable hU hme hbd) hsq hEq hres
  change 2*D*√(Ω r+r) < θ r at hgap
  linarith only [hcontra,hgap]

end MAKH.Profile
