module
public import MAKH.IntrinsicDolbeault
public import MAKH.KahlerMassAtlas

@[expose] public section
noncomputable section

open Bundle Manifold Filter Topology
open MAKH.KahlerMass MAKH.AH
open scoped Manifold ContDiff
namespace MAKH.Dolbeault

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {J : E → E →L[ℝ] E} {z : E}

set_option maxHeartbeats 500000

/-- In the integrable case both exterior derivatives have only the mixed
component. The sign of dᶜ and the factor of two are fixed simultaneously. -/
theorem integrable (hJ : DifferentiableAt ℝ J z)
    (hs : ∀ᶠ y in 𝓝 z, ∀ X, J y (J y X) = -X)
    (hn : ∀ X Y, nijenhuis J z X Y = 0) (hu : ContDiffAt ℝ 2 u z) (X Y : E) :
    exterior (delBar J u) z X Y = mixed J (delBar J u) z X Y ∧
    exterior (del J u) z X Y = mixed J (del J u) z X Y ∧
    mixed J (del J u) z X Y = -mixed J (delBar J u) z X Y ∧
    (Chart.ddc J u z X Y : ℂ) = Complex.I *
      (mixed J (delBar J u) z X Y - mixed J (del J u) z X Y) ∧
    (Chart.ddc J u z X Y : ℂ) = 2 * Complex.I * mixed J (delBar J u) z X Y ∧
    (Chart.complexHessian J u z X Y : ℂ) = Complex.I * mixed J (delBar J u) z X Y := by
  have hi := ddc_invariant hJ hs hu X Y (hn X Y)
  refine ⟨?_,?_,?_,?_,?_,complex_hessian hu hJ X Y⟩ <;>
    simp only [mixed,delBar,del,exterior_one _ _ hu hJ,hi] <;>
    ring_nf <;> simp [Complex.I_sq]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {I : EndField E M} {φ : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

/-- Dolbeault identity in the preferred chart at each manifold point.
The preferred chart need not be holomorphic. -/
theorem complex_hessian_integrable (hj : IsComplexField I) (hn : NijenhuisZero I)
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (x : M) (X Y : E) :
    let j := inFrame I x
    let f := localPotential E φ x
    let y := chartAt E x x
    (Chart.ddc j f y X Y : ℂ) = 2 * Complex.I * mixed j (delBar j f) y X Y ∧
    (Chart.complexHessian j f y X Y : ℂ) = Complex.I * mixed j (delBar j f) y X Y := by
  intro j f y
  have hu : ContDiffAt ℝ 2 f y :=
    (potential_smoothOn hφ x (by simp [mfld_simps] :
      (extChartAt I₀ x).target ⊆ (chartAt E x).target)).contDiffAt (extChartAt_target_mem_nhds (I:=I₀) x)
  have hJ := ((hj.1 x).contDiffAt (extChartAt_target_mem_nhds (I:=I₀) x)).differentiableAt (by simp)
  have hi : ∀ᶠ z in 𝓝 y, ∀ V, j z (j z V) = -V := by
    filter_upwards [extChartAt_target_mem_nhds (I:=I₀) x] with z hz
    exact frame_square hj x hz
  exact (integrable hJ hi (hn x) hu X Y).2.2.2.2


/-- The usual integrability hypothesis from the existence of local
holomorphic coordinates implies the identities in every center chart. -/
theorem complex_hessian_of_atlas {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hj : IsComplexField I)
    (hatlas : ∀ p : M, ∃ (F : M → V) (j₀ : V →L[ℝ] V),
      Function.Injective (mvfderiv I₀ F p) ∧
      ∀ᶠ q in 𝓝 p, ContMDiffAt I₀ 𝓘(ℝ,V) 2 F q ∧
        ∀ X, mvfderiv I₀ F q (I q X) = j₀ (mvfderiv I₀ F q X))
    (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ) (x : M) (X Y : E) :
    let j := inFrame I x
    let f := localPotential E φ x
    let y := chartAt E x x
    (Chart.ddc j f y X Y : ℂ) = 2 * Complex.I * mixed j (delBar j f) y X Y ∧
    (Chart.complexHessian j f y X Y : ℂ) = Complex.I * mixed j (delBar j f) y X Y :=
  complex_hessian_integrable hj (nijenhuis_zero_of_atlas hj hatlas) hφ x X Y

theorem real_type11 {j : E →L[ℝ] E} {η : E →L[ℝ] E →L[ℝ] ℝ}
    (hj : ∀ X, j (j X) = -X) (hs : ∀ X Y, η X Y = -η Y X)
    (ht : ∀ X Y, η (j X) (j Y) = η X Y) (X Y : E) :
    η X (j Y) = η Y (j X) ∧ η (j X) (j (j Y)) = η X (j Y) := by
  refine ⟨?_,ht X (j Y)⟩
  rw [← ht X (j Y),hj,map_neg,hs (j X),neg_neg]

end MAKH.Dolbeault
