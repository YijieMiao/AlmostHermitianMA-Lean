module

public import MAKH.CTWSolveAtlas
public import TauCeti.Analysis.PDE.Regularity.Smooth
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import TauCeti.Analysis.PDE.DirichletProblem

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold ENNReal Distributions InnerProductSpace

namespace MAKH.CTW
open SobolevH1

/-- Interior regularity for a divergence equation with both drift and mass.
Only compactly supported smooth tests are needed. The local forcing has
all Sobolev orders on smaller balls by its classical smoothness. -/
theorem smooth_of_test_equation {d : Type*} [Fintype d] [DecidableEq d]
    {Ω : Opens (EuclideanSpace ℝ d)}
    {a : EuclideanSpace ℝ d → Matrix d d ℝ} {lo Λ : ℝ}
    {β : EuclideanSpace ℝ d → EuclideanSpace ℝ d} {c f : EuclideanSpace ℝ d → ℝ}
    (hel : UniformlyEllipticOn (Ω : Set _) a lo Λ)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω)
    (hb : ContDiffOn ℝ ∞ β Ω) (hc : ContDiffOn ℝ ∞ c Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (hcoeff : MemLp (fun x => energyIntegrand (a x) (β x) (c x)) ⊤
      (volume.restrict (Ω : Set _)))
    (hlp : MemLp f 2 (volume.restrict (Ω : Set _)))
    {u : W1p volume Ω 2}
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a β c u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x in (Ω : Set _), f x * φ x) :
    ∃ g : EuclideanSpace ℝ d → ℝ, ContDiffOn ℝ ∞ g Ω ∧
      (W1p.value u : EuclideanSpace ℝ d → ℝ) =ᵐ[volume.restrict (Ω : Set _)] g := by
  have hweak := (forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    hcoeff (hlp.toLp f) u).mpr (fun φ => by
      rw [hu]
      apply integral_congr_ae
      filter_upwards [hlp.coeFn_toLp] with x hx
      rw [hx])
  refine hel.exists_contDiffOn_ae_eq_of_contDiffOn ha hb hc (f:=f) ?_ ?_
  · intro x hx
    obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
    let V : Opens (EuclideanSpace ℝ d) := ⟨ball x r,isOpen_ball⟩
    exact ⟨V,mem_ball_self hr,fun k =>
      Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact k Ω.isOpen
        (hf.of_le (by simp)) (isCompact_closedBall x r) ball_subset_closedBall hr'⟩
  · intro v
    rw [hweak]
    apply integral_congr_ae
    filter_upwards [hlp.coeFn_toLp] with x hx
    rw [hx]

end MAKH.CTW
