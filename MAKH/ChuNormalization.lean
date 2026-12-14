module

public import MAKH.SectionTwoTrace
public import MAKH.CTWSolveLinear
public import MAKH.CTWIdentity

@[expose] public section
noncomputable section
open Bundle Module
open scoped Manifold ContDiff
namespace MAKH.Chu
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.CTW MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The chart normalization in TWWY §2, which omits the factor 1/2
present in their (1.8), and in the present paper, §4.3. -/
theorem half_potential (J : E → E →L[ℝ] E) (u : E → ℝ) (x X Y : E) :
    type11 (J x) (ddc J (fun z => u z / 2) x) X Y = complexHessian J u x X Y := by
  have he : (fun z => u z / 2) = ((1/2:ℝ) • u) := by
    funext z
    rw [Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  have h := complex_smul u J (1/2) x X Y
  unfold complexHessian at h ⊢
  linarith only [h]

variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)

/-- Both identities of the display in the proof of Theorem 1.1. The
trace in the second identity is cut out by the actual exterior powers.
The reference form here is ωg even when χ is different. -/
theorem normalization (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (φ : M → ℝ) :
    (∀ (p : M) (z X Y : E), type11 (inFrame J p z)
      (ddc (inFrame J p) (localPotential E (fun q => φ q / 2) p) z) X Y =
      complexHessian (inFrame J p) (localPotential E φ p) z X Y) ∧
    ∃! v : M → ℝ, TraceDensity n hw hw φ v ∧
      ∀ p, (n:ℝ) • (realWedge (atCenter ωg p) (center_skew hw p) ^ (n-1) *
        realWedge (direction (inFrame J p) (localPotential E φ p) (chartAt E p p))
          (direction_skew _ _ _)) =
        (v p - (n:ℝ)) • realWedge (atCenter ωg p) (center_skew hw p) ^ n := by
  refine ⟨fun p z X Y => half_potential (inFrame J p) (localPotential E φ p) z X Y,?_⟩
  obtain ⟨f,hf⟩ := (exists_unique_canonical hd hj hw φ).exists
  have ht := Abp.trace_identity hd hj hw hf
  refine ⟨_,⟨ht,?_⟩,fun _ h => (trace_exists hd hj hw hw φ).unique h.1 ht⟩
  intro p
  rw [add_sub_cancel_left]
  exact (canonical_iff_wedge hd hj).mp hf p

end MAKH.Chu
