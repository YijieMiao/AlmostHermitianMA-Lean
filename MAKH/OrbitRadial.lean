module

public import MAKH.OrbitQuadratic
public import MAKH.AccelQ
public import MAKH.AccelSlope
public import MAKH.OrbitTransportFamily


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

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint

open MAKH.OrbitCenter CovariantDerivative

/-- Levi-Civita expression for the second variation appearing in Lemma 3.3.
The curve in the last term moves both endpoints. -/
def radialValue (x : M) (φ w : M → ℝ) (B r p q L : ℝ)
    (h : ℝ → TangentSpace I₀ x) (H : TangentSpace I₀ x → ℝ → TangentSpace I₀ x)
    (P : ∀ X : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
      TangentSpace I₀ (maximalGeodesic I₀ M x X t)) (X : TangentSpace I₀ x) : ℝ :=
  let W := base (I:=I₀) w x
  let R := fun z => deriv (deriv (φ ∘ Accel.endpoint x X (P X) (h z) (H X z))) 0
  L*r^2 * (Jet.d2 W 0 X X + Paired.weightForm B r p q (fderiv ℝ W 0 X) h (H X)) +
    hessian I₀ φ x X X - ∫ z, R z ∂intervalLaw

theorem chosen_estimate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {j : V →L[ℝ] V} {d : V →L[ℝ] V →L[ℝ] V}
    {ξ : V →L[ℝ] ℝ} {h : ℝ → V} {p G N r : ℝ}
    (hj : ∀ X, ‖j X‖ = ‖X‖) (hG : ‖ξ‖ ≤ G) (hN : ∀ v, ‖d v‖ ≤ N*‖v‖)
    (hp : 1 ≤ p) (hr : 0 < r) (hh : ContinuousOn h Paired.segment)
    (hz : (∫ z,h z ∂intervalLaw) = 0) (hb : ∀ z ∈ Paired.segment, ‖h z‖ ≤ 4*r)
    (X : V) (hX : ‖X‖ = 1) :
    let H := Paired.chosen j d ξ p h X
    ContinuousOn H Paired.segment ∧ (∫ z,H z ∂intervalLaw) = 0 ∧
      ∀ z ∈ Paired.segment, ‖H z‖ ≤ (2*G+N/2)*4*r := by
  obtain ⟨ha,hb',hc⟩ := Paired.chosen_bound (d:=d) hj hG hp hh hz hb X hX
  have hN' : ‖d‖ ≤ N := d.opNorm_le_bound (by simpa [hX] using (norm_nonneg _).trans (hN X)) hN
  refine ⟨ha,hb',?_⟩
  intro z hz'
  exact (hc z hz').trans (by linarith only [mul_le_mul_of_nonneg_right hN' hr.le])

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000 in
theorem radial_test {x : M} {F : Frame (I:=I₀) x} {φ w : M → ℝ}
    {θ : ℝ → ℝ} {δ ρ r R m B D G N : ℝ} {h : ℝ → TangentSpace I₀ x}
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hF : SmoothFrame δ F) (hd : 0 < δ) (hd' : δ ≤ ρ)
    (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (hw' : ContMDiff I₀ 𝓘(ℝ) ∞ w)
    (hh : ContinuousOn h Paired.segment) (hb : ∀ z ∈ Paired.segment, ‖h z‖ ≤ δ/2)
    (hb' : ∀ z ∈ Paired.segment, ‖h z‖ ≤ 4*r)
    (hz : (∫ z,h z ∂intervalLaw) = 0) (hr : r ∈ Ioo 0 R)
    (hc : cost intervalLaw id B h = r^2) (hs : ContDiffOn ℝ ∞ θ (Ioi 0)) (hθ : Monotone θ)
    (hi : IntegrableOn (fun t => θ t/t) (Ioc 0 R))
    (hm : IsGreatest (paperValues (I:=I₀) φ (fun y => Real.exp (w y)) θ B ρ) m)
    (hvalue : paperRatio (I:=I₀) φ (fun y => Real.exp (w y)) θ B x h = m)
    (hD : 0 ≤ D) (hcov : ∀ X Z : TangentSpace I₀ x, ‖X‖ = 1 → ‖Z‖ = 1 →
      ‖alongCurve (leviCivitaConnection I₀ M) (maximalGeodesic I₀ M x X)
        (fun t : ℝ => F (t • X) Z) 0‖ ≤ D)
    (hN : ∀ v, ‖nablaJ J x v‖ ≤ N * ‖v‖) (hp : 1 ≤ 2 - θ r)
    (hG : ‖fderiv ℝ (base (I:=I₀) w x) 0‖ ≤ G)
    (P : ∀ X : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
      TangentSpace I₀ (maximalGeodesic I₀ M x X t)) (hP : ∀ X, Accel.Radial X (P X)) :
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let W := base (I:=I₀) w x
    let H := Paired.chosen (J x) (nablaJ J x) (fderiv ℝ W 0) p h
    ∃ Y : TangentSpace I₀ x → ℝ → TangentSpace I₀ x, ∀ X, ‖X‖ = 1 →
      ContinuousOn (Y X) Paired.segment ∧ (∫ z, Y X z ∂intervalLaw) = 0 ∧
      (∀ z ∈ Paired.segment, ‖Y X z‖ ≤ ((2*G+N/2+D)*4)*r) ∧
      Paired.Q B r p q L (base (I:=I₀) φ x) W (endpoint φ F) h X (Y X) =
        radialValue x φ w B r p q L h H P X := by
  intro L p q W H
  have hdata := data (m:=m) hF hd hφ hw' hh hb hz hr hc hs hθ hi
  have hcost : 0 < cost intervalLaw id B h := hc.symm ▸ pow_pos hr.1 2
  have hmax := maximizes hF.1 hd' hm hvalue hcost
  have hjx (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,map_neg,
      hw.2.1,neg_neg]
  let A := fun X => deriv (Accel.gauge x F X (P X)) 0
  refine ⟨fun X z => H X z + A X (h z),?_⟩
  intro X hX
  obtain ⟨hH,hH₀,hH₁⟩ := chosen_estimate (d:=nablaJ J x) hjx hG hN hp hr.1 hh hz hb' X hX
  obtain ⟨hc₁,hc₂,_,_,hQ⟩ := Accel.radial_Q x hF hd (hP X) hφ hdata hmax hH hH₀
  refine ⟨hc₁,hc₂,?_,?_⟩
  · intro z hz'
    have hA : ‖A X‖ ≤ D := Accel.gauge_slope x hF hd (hP X) hD (fun Z => hcov X Z hX)
    have hb₁ : ‖A X (h z)‖ ≤ D*(4*r) := ((A X).le_opNorm _).trans
      (mul_le_mul hA (hb' z hz') (norm_nonneg _) hD)
    have hbound : ‖H X z‖ ≤ (2*G+N/2)*4*r := hH₁ z hz'
    exact (norm_add_le _ _).trans (by
      linarith only [hb₁,hbound])
  · unfold radialValue
    rw [← (central_jet hφ x X).2]
    exact hQ

end MAKH.Profile
