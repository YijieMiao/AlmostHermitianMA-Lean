module

public import MAKH.EKClassical
public import MAKH.EKApproxBoundary
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.TietzeExtension

@[expose] public section

open Matrix Set Metric Filter Topology
open scoped ContDiff
namespace MAKH.Frozen

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype d]

/-- Uniform boundary approximation without an extension or a modulus as input. -/
theorem smooth_boundary [FiniteDimensional ℝ V] {w : V → ℝ}
    (hw : ContinuousOn w (closedBall 0 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : V → ℝ, ContDiff ℝ ∞ g ∧ ∀ y, ‖y‖ = 1 → |w y - g y| ≤ ε := by
  let f : C(↥(closedBall (0:V) 1), ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hw⟩
  obtain ⟨a,ha⟩ := f.exists_restrict_eq isClosed_closedBall
  obtain ⟨g,hg,hs,_⟩ := a.continuous.exists_contDiff_approx ⊤
    (continuous_const (y:=ε)) (fun _ => hε)
  refine ⟨g,hg,?_⟩
  intro y hy
  have he : a y = w y :=
    DFunLike.congr_fun ha (⟨y,mem_closedBall_zero_iff.mpr hy.le⟩ : ↥(closedBall (0:V) 1))
  rw [← he,abs_sub_comm,← Real.dist_eq]
  exact (hs y).le

variable [DecidableEq d] [Nonempty d] {l L l' L' : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- Interior approximability by solutions of other equations with common
ellipticity implies solvability on the unit ball with continuous data. -/
theorem dirichlet_of_interior_approx (hl : 0 < l) (hl' : 0 < l') (hL' : l' ≤ L')
    (ha : ClassicalInteriorApprox e l L l' L') : DirichletOnUnit e l L := by
  obtain ⟨D,ν,hD,hν,hek⟩ := classical_ek (d:=d) hl' hL'
  obtain ⟨τ,β,hτ,ht,hβ,hf⟩ := flatness_of_classical_approx e hD.le hν hek ha
  obtain ⟨_,_,hd,_⟩ := Perron.Smooth.pde_of_flatness e hl hτ ht hβ hf
  exact hd

/-- Only values on the boundary and residuals of exact comparison solutions
enter this sufficient condition. -/
theorem dirichlet_of_residual (hl : 0 < l) (hl' : 0 < l') (hL' : l' ≤ L')
    (ha : ApproximateDirichlet e l L l' L') : DirichletOnUnit e l L :=
  dirichlet_of_interior_approx hl hl' hL' (interior_of_approximate_dirichlet e hl ha)

/-- Once a classical replacement exists, even a viscosity solution outside
the smooth Perron class must agree with the replacement on the closed ball. -/
theorem regular_of_dirichlet (hl : 0 < l) (hD : DirichletOnUnit e l L)
    {G : Matrix d d ℝ → ℝ} (hG : UnitOperator l L G)
    {u : E → ℝ} (hc : ContinuousOn u (closedBall 0 1))
    (hs : Perron.IsSubsolution e G u) (ht : Perron.IsSupersolution e G u) :
    ∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 u y ∧ G (hessian e u y) = 0 := by
  obtain ⟨v,hv,hb,hd⟩ := hD G hG u hc
  have he : EqOn u v (closedBall (0:E) 1) := by
    intro y hy
    have h := Perron.compare_residual e hl (fun Q N hn => (hG.2.2.2 Q N hn).1)
      hc hs ht hv (fun z hz => (hd z hz).1) (fun z hz => (hb z hz).symm)
      (C:=(2 * Fintype.card d * l)⁻¹) (μ:=0)
      (le_of_eq (mul_inv_cancel₀ (by positivity : (2:ℝ) * Fintype.card d * l ≠ 0)).symm)
      (fun z hz => by rw [(hd z hz).2,abs_zero]) y hy
    exact (sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using h.2) (abs_nonneg _)))).symm
  intro y hy
  have h : ContDiffAt ℝ 2 u y := (hd y hy).1.congr_of_eventuallyEq
    (he.eventuallyEq_of_mem (mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall))
  exact ⟨h,Perron.equation_at hs ht hy h⟩

end MAKH.Frozen
