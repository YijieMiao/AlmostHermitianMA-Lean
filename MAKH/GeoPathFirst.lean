module

public import MAKH.GeoPathJacobi
public import MAKH.GeoPathPairing
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}



variable (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
  {a b : ℝ → M} {s : ℝ}

include hn

/-- First variation with both endpoints moving. The identity for squared
distance remains valid at the diagonal. -/
theorem first_sq (ha : ContMDiffAt 𝓘(ℝ) I ∞ a s)
    (hb : ContMDiffAt 𝓘(ℝ) I ∞ b s) (hxy : dist (a s) (b s) < r) :
    HasDerivAt (fun q ↦ dist (a q) (b q) ^ 2 / 2)
      (pairing I (fun q ↦ segment I r (a q) (b q)) s 1 -
        pairing I (fun q ↦ segment I r (a q) (b q)) s 0) s := by
  let F : ℝ → ℝ → M := fun q ↦ segment I r (a q) (b q)
  have hF : ∀ t ∈ uIcc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2
      (fun z : ℝ × ℝ ↦ F z.1 z.2) (s,t) := by
    rw [uIcc_of_le zero_le_one]
    exact fun _ ht ↦ (variation_smooth hn ha hb hxy (short_interval hn hxy ht)).of_le
      (by simp)
  have hd := hasDerivAt_energy_curveVelocity_fst (F:=F) (u:=s) hF
  have h0 : (∫ t in (0:ℝ)..1, inner ℝ (curveVelocity I (fun q ↦ F q t) s)
      (acceleration (leviCivitaConnection I M) (F s) t)) = 0 := by
    rw [intervalIntegral.integral_congr (g:=fun _ ↦ (0:ℝ)) ?_,
      intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only [F]
    rw [segment_geodesic hn hxy ht, inner_zero_right]
  rw [h0, sub_zero] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [(ha.continuousAt.dist hb.continuousAt).eventually
    (gt_mem_nhds hxy)] with q hq
  exact (segment_energy hn hq).symm

/-- First derivative of genuine Riemannian distance off the diagonal. -/
theorem first (ha : ContMDiffAt 𝓘(ℝ) I ∞ a s)
    (hb : ContMDiffAt 𝓘(ℝ) I ∞ b s) (hxy : dist (a s) (b s) < r)
    (hne : a s ≠ b s) :
    HasDerivAt (fun q ↦ dist (a q) (b q))
      ((pairing I (fun q ↦ segment I r (a q) (b q)) s 1 -
        pairing I (fun q ↦ segment I r (a q) (b q)) s 0) / dist (a s) (b s)) s := by
  have hd := (first_sq hn ha hb hxy).const_mul 2
  have h : (fun q ↦ 2 * (dist (a q) (b q) ^ 2 / 2)) =
      (fun q ↦ dist (a q) (b q) ^ 2) := by ext; ring
  rw [h] at hd
  have hp := dist_pos.mpr hne
  have hs := hd.sqrt (pow_ne_zero 2 hp.ne')
  simpa only [Real.sqrt_sq dist_nonneg, mul_div_mul_left _ _ (two_ne_zero' ℝ)] using hs

end MAKH.GeoPath
