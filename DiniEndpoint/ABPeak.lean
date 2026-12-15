module

public import DiniEndpoint.ABAttain

/-!
# Excluding the boundary and obtaining the signed derivative estimate

Here u, v, w are the preceding, present and subsequent potentials.
The two local Hessian majorants come from the weighted upper bounds
and the control of the variation of the weights.
-/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology
open scoped ContDiff Manifold
namespace MAKH.AB

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  {u v w q : M → ℝ} {x : M}

open MAKH.Profile
variable {p : ℕ} {K t μ β ρ L U d m : ℝ} {c : M → ℝ}

def penaltyAt (L β : ℝ) (c : M → ℝ) (x : M) := c x + L^3 * β

/-- Information obtained from a maximum in the open disk bundle. -/
structure Peak (p : ℕ) (u v w q c : M → ℝ) (K t μ β ρ L U d m : ℝ)
    (x : M) (X z : TangentSpace I x) : Prop where
  unit : ‖X‖ = 1
  interior : ‖z‖ < ρ
  maximum : ∀ (y : M) (Y a : TangentSpace I y), ‖Y‖ = 1 → ‖a‖ ≤ ρ →
    test p K (L/t) v w q (penaltyAt L β c) y Y a ≤
      test p K (L/t) v w q (penaltyAt L β c) x X z
  radius : L^2 * (K*‖z‖^2/2) ≤ t
  lower : mvfderiv I v x z + (K*‖z‖^2/2)*(c x+L^3*β) ≤ w (riemannianExp I M x z) - w x
  upper : w (riemannianExp I M x z) - w x ≤
    mvfderiv I u x z + (K*‖z‖^2/2)*(c x+U*d+U*β) + U*t*μ
  touch : m - score p K v q x X ≤ 2*L*U*μ
  high : 1/8 ≤ score p K v q x X

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompactSpace M] in
theorem Peak.signed {X z : TangentSpace I x}
    (h : Peak p u v w q c K t μ β ρ L U d m x X z)
    (hL : 0 < L) (hU : 0 ≤ U) (hd : 0 ≤ d) (hb : 0 ≤ β) (ht : 0 < t)
    (hK : 0 < K) (hlarge : U ≤ L^3) :
    (mvfderiv I v x z - mvfderiv I u x z)/t ≤ U*μ + U/L^2*d :=
  one_sided hL hU hd hb ht (by positivity) h.radius hlarge h.lower h.upper

theorem disk_radius (hL : 0 < L) (ht : 0 < t) (hK : 0 < K)
    (hμ : 0 < μ) (hβ : μ ≤ β) :
    ∃ ρ : ℝ, 0 < ρ ∧ K*ρ^2*L^2*β = t*μ := by
  have := hμ.trans_le hβ
  refine ⟨√(t*μ/(K*L^2*β)),by positivity,?_⟩
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- The lower estimate compares with zero in the same fiber.
For the upper estimate only the preceding potential is differentiated. -/
theorem interior_peak [Nonempty M] [Nontrivial (FrameSpace E)]
    (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (hw : Continuous w) (hq : Continuous q) (hc : Continuous c)
    (hL : 0 < L) (ht : 0 < t) (hK : 0 < K) (hU : 0 ≤ U)
    (hμ : 0 < μ) (hb : μ ≤ β) (hr : 0 < ρ) (he : K*ρ^2*L^2*β = t*μ)
    (hboundary : U + 4*U*L^2 < L^3) (hsmall : 2*L*U*μ ≤ 1/8)
    (hm : 1/4 < m)
    (hstart : ∃ (x : M) (X : TangentSpace I x), ‖X‖ = 1 ∧ score p K v q x X = m)
    (hvw : ∀ x, |w x - v x| ≤ U*t*μ)
    (huw : ∀ x, |w x - u x| ≤ U*t*μ/2)
    (hV : ∀ x y, dist x y ≤ ρ → ∀ Y : TangentSpace I y,
      hessian I v y Y Y ≤ K*(c x+U*β)*‖Y‖^2)
    (hU' : ∀ x y, dist x y ≤ ρ → ∀ Y : TangentSpace I y,
      hessian I u y Y Y ≤ K*(c x+U*d+U*β)*‖Y‖^2) :
    ∃ (x : M) (X z : TangentSpace I x), Peak p u v w q c K t μ β ρ L U d m x X z := by
  have hβ := hμ.trans_le hb
  have hcut : U < L^3 := by linarith only [hboundary,show 0 ≤ 4*U*L^2 by positivity]
  have hp : 0 < L/t := by positivity
  obtain ⟨x,X,z,hX,hz,hmax⟩ :=
    test_maximum hv hw hq (hc.add continuous_const) hr.le p K (L/t) (c:=penaltyAt L β c)
  let y := riemannianExp I M x z
  let k := K*‖z‖^2/2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hv' := geodesic_upper hv z (B:=K*(c x+U*β))
    (fun a ha => hV x a (ha.trans hz))
  have hu' := geodesic_upper hu z (B:=K*(c x+U*d+U*β))
    (fun a ha => hU' x a (ha.trans hz))
  have lo : mvfderiv I v x z + k*(c x+L^3*β) ≤ w y - w x := by
    have h := hmax x X 0 hX (by simpa using hr.le)
    simp only [test,penaltyAt,norm_zero,riemannianExp_zero,map_zero,
      zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,zero_mul,sub_zero] at h
    have hh := (mul_le_mul_iff_right₀ hp).mp (le_of_add_le_add_left h)
    dsimp [k,y]
    linarith only [hh]
  have up : w y - w x ≤ mvfderiv I u x z + k*(c x+U*d+U*β) + U*t*μ := by
    dsimp [k,y]
    linarith only [hu',(abs_le.mp (huw x)).1,(abs_le.mp (huw y)).2]
  have hboundary' : k*(L^3-U)*β ≤ 2*U*t*μ := by
    dsimp [k,y] at lo ⊢
    linarith only [lo,hv',(abs_le.mp (hvw x)).1,(abs_le.mp (hvw y)).2]
  have hi : ‖z‖ < ρ := by
    refine hz.lt_of_ne ?_
    intro eq
    dsimp [k] at hboundary'
    rw [eq] at hboundary'
    have h := mul_lt_mul_of_pos_right hboundary (show 0 < K*ρ^2*β by positivity)
    linarith only [h,hboundary',congrArg (fun a => U*a) he]
  have hrad : L^2*k ≤ t := by
    apply le_of_mul_le_mul_right _ hβ
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2)
      (show 0 ≤ K*L^2*β by positivity)
    dsimp [k]
    linarith only [h₁,he,mul_le_mul_of_nonneg_left hb ht.le,mul_pos ht hβ]
  obtain ⟨x₀,X₀,hX₀,h₀⟩ := hstart
  have h := hmax x₀ X₀ 0 hX₀ (by simpa using hr.le)
  simp only [test,penaltyAt,norm_zero,riemannianExp_zero,map_zero,h₀,
    zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,zero_mul,sub_zero] at h
  have h1 : w y - v x - mvfderiv I v x z - k*(c x+L^3*β) ≤ U*t*μ := by
    have h2 := mul_nonneg hk (mul_nonneg (sub_nonneg.mpr hcut.le) hβ.le)
    dsimp [y,k] at h2 ⊢
    linarith only [h2,hv',(abs_le.mp (hvw y)).2]
  have h2 := mul_le_mul_of_nonneg_left h1 hp.le
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (hvw x₀)).1 hp.le
  have htouch : m - score p K v q x X ≤ 2*L*U*μ := by
    have h4 : L/t*(U*t*μ) = L*U*μ := by field_simp
    dsimp [k,y] at h2
    linarith only [h,h2,h3,h4]
  exact ⟨x,X,z,hX,hi,hmax,hrad,lo,up,htouch,by linarith only [hm,hsmall,htouch]⟩

end MAKH.AB
