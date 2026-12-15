module
public import DiniEndpoint.ABLLPlane
public import DiniEndpoint.ABLLHorizontalScalar
public import DiniEndpoint.ABAUXDiskDiff
public import DiniEndpoint.ABDetLiftTrace
/-! The horizontal inequality at an interior maximum. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold NNReal
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4096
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


variable {R₀ C₀ B₀ ε₀ r δ Z d : ℝ} {e : Frame (I:=𝓘(ℝ,E)) x}
local notation "Tx" => TangentSpace I₀ x
local notation "a₀" => (fun y => f t y+(v y-u y)/t)
local notation "b₀" => (fun y => f (2*t) y+(w y-v y)/(2*t))

theorem ComparisonPoint.horizontal_core
    (h : ComparisonPoint n hw o F u v w f Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hp : DiskParameters p κ A C B H D G L U Q)
    (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ) (hδ : P/K ≤ δ)
    (q : DiagonalGauge n J ωg v a₀ x) (hq : q.controls C₀)
    (hr : 0 < r) (hf : SmoothFrame (I:=I₀) (x:=x) r e)
    (hR : 0 ≤ R) (T₀ : Tx →L[ℝ] Tx) (hT : ‖T₀‖ ≤ R*‖z‖)
    (ht : t ≤ μ) (hU : R ≤ U) (hU' : 2*(1+G+R₀) ≤ U)
    (hA : 5*B+3*D ≤ U) (hD : (1+gradCost B D)*max d 0 ≤ U)
    (hZ : diffCost p A C H B D G+2*L*U ≤ Z)
    (hl : b₀ (riemannianExp I₀ M x z) - a₀ x - mvfderiv I₀ a₀ x z -
      R*K*‖z‖^2*q.mass ≤ q.lift T₀ (fun a => OrbitCenter.endpoint (I:=I₀) (x:=x) w e a -
        base (I:=I₀) v x a.1 - covector (I:=I₀) (x:=x) v e a.1 a.2) z)
    (hpen : let c := fun y => cap p (maximum E p K P κ A C v) (phase E P κ A C v y)
            q.lift T₀ (fun a => (K/2)*‖a.2‖^2*base (I:=I₀) (penaltyAt L β c) x a.1) z ≤
              K*‖z‖^2*d*(1+q.mass+q.energy (base (I:=I₀) v x)+gradCost B D*β/t)) :
    Horizontal (E:=E) p K P κ A C L t μ β U Z (coercion κ C₀) R u v w x X z e := by
  let m := maximum (M:=M) E p K P κ A C
  let c := fun y => cap p (m v) (phase E P κ A C v y)
  let Bv := q.mass+q.energy (base (I:=I₀) v x)
  have hM := q.mass_ge_zero
  have hE := q.energy_ge_zero (base (I:=I₀) v x)
  have hB : 0 ≤ Bv := add_nonneg hM hE
  have hP := h.original.positive
  have hPK := h.original.order
  have hK := zero_lt_one.trans_le (hP.trans hPK)
  have ht₀ := h.positive
  have hL := zero_lt_one.trans_le hp.large
  have hv := h.jets.smooth
  have hw' := h.nextJets.smooth
  have hc : ContMDiff I₀ 𝓘(ℝ) ∞ c := cap_smooth hv P κ A C _ p
  have hχ : 0 ≤ gradCost B D := by unfold gradCost; linarith only [hp.regularizer,hp.jets,hp.height]
  obtain ⟨s,hs,hy⟩ := h.coercive hd hJ hg hp hrg hδ q hq
  let l := supportedPlane (I:=I₀) (x:=x) v w (penaltyAt L β c) K (L/t) e s
  have hc' : ContDiffAt ℝ 2 (base (I:=I₀) (penaltyAt L β c) x) 0 :=
    ((base_smooth (φ:=penaltyAt L β c) (hc.add contMDiff_const) x).of_le (by simp)).contDiffAt
  obtain ⟨hl₀,he⟩ := q.lift_plane T₀ z hs.1
    ((base_smooth hv x).contDiffAt.of_le (by simp)) hc'
    ((covector_smooth hv hr hf).of_le (by simp))
    ((endpoint_smooth hf hw' 0 (by simpa using hr) z).of_le (by simp)) K (L/t)
  have hcoef (i : Fin n) : 2*q.g i ≤ U*K := by
    have hu : √P ≤ K := (Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩ : √P ≤ P).trans hPK
    have hH := (hessianSup_le_iff hv (mul_nonneg hp.hessian.le hK.le)).mp h.jets.hess x
    have hh := q.g_bound hd hJ hw hg hv (hrg.geo.raw x) (hP.trans hPK) hH
      ((h.jets.grad x).trans (mul_le_mul_of_nonneg_left hu zero_le_two)) i
    linarith only [hh,mul_le_mul_of_nonneg_right hU' hK.le]
  obtain ⟨h0,_,hps,_⟩ := h.peak.second hv hw' hc hK ht₀ hL hr hf hs
  have hY : ‖T₀ X‖ ≤ R*‖z‖ := (T₀.le_opNorm X).trans (by rw [h.peak.unit,mul_one]; exact hT)
  refine ⟨s,T₀ X,t*Bv,t*q.mass,-(t*q.lift T₀ l z),hs,hY,mul_nonneg ht₀.le hM,
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hE) ht₀.le,?_,
    q.trace_horizontal hd hJ hw hg T₀ hl₀ h0 hps hL ht₀ hK hcoef X h.peak.unit⟩
  have h1 := (sub_le_sub_right (h.density_horizontal hp) (R*K*‖z‖^2*q.mass)).trans hl
  rw [show R*K*‖z‖^2*q.mass = R*(K*‖z‖^2)*q.mass by ring] at h1
  have h2 : L^2*(K*‖z‖^2) ≤ t := by rw [← mul_assoc]; exact (h.radius_bounds hp).1
  have h3 : 0 ≤ K*‖z‖^2 := by positivity
  have h4 : q.lift T₀ (fun a => (K/2)*‖a.2‖^2*base (I:=I₀) (penaltyAt L β c) x a.1) z ≤
      K*‖z‖^2*d*(1+Bv+gradCost B D*β/t) := by
    unfold Bv
    rw [← add_assoc]
    exact hpen
  exact horizontal_scalar hL ht₀ ht h.majorant hR hM hB hχ h3 h2 hU hA hZ hD hy h1 h4 he

end MAKH.AB.Auxiliary
