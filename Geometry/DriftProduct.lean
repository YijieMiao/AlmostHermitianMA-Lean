module

public import MAKH.OrbitTransportPoint
public import MAKH.UnitaryTensor

/-! Product rules for the almost complex drift in a parallel frame.
The intrinsic identity uses the same raw tensor as the endpoint proof.
The identities for paths are pointwise, with no estimates as hypotheses. -/

@[expose] public section
noncomputable section
open Bundle Manifold MAKH.AH MAKH.GeoPath MAKH.Intrinsic
open scoped Manifold ContDiff
namespace MAKH.AB.Drift

set_option maxHeartbeats 1300000

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

/-- Before polarization, the two slots of the raw tensor have different roles. -/
theorem raw_identity (J : EndField E M) (x : M) (X Y : TangentSpace I₀ x) :
    TwoPoint.raw J x X Y =
      nablaJ J x (J x X) Y - nablaJ J x X (J x Y) := by
  change nablaJ J x (inFrame J x (chartAt E x x) X) Y -
    nablaJ J x X (inFrame J x (chartAt E x x) Y) = _
  rw [Orbit.complex_at_centre J x X, Orbit.complex_at_centre J x Y]

end

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : ℝ}

/-- Section 5.1, Step 4. In the Levi-Civita parallel frame A is the matrix
of J, N is the tensor ∇J, and their derivatives in the direction z are
A₁ = ∇_z J and N₁ = ∇_z(∇J). The two copies of X are constant. -/
theorem raw_derivative {A : ℝ → V →L[ℝ] V} {N : ℝ → V →L[ℝ] V →L[ℝ] V}
    {A₁ : V →L[ℝ] V} {N₁ : V →L[ℝ] V →L[ℝ] V}
    (hA : HasDerivAt A A₁ s) (hN : HasDerivAt N N₁ s) (X : V) :
    HasDerivAt (fun t => N t (A t X) X - N t X (A t X))
      (N₁ (A s X) X + N s (A₁ X) X - N₁ X (A s X) - N s X (A₁ X)) s := by
  have hx := hasDerivAt_const s X
  have h := ((hN.clm_apply (hA.clm_apply hx)).clm_apply hx).sub
    ((hN.clm_apply hx).clm_apply (hA.clm_apply hx))
  simpa only [map_zero, add_zero, _root_.add_apply, sub_add_eq_sub_sub] using! h

/-- Section 4.1, Step 2. Both frame vectors vary. The twofold product
rule accounts for all three factors of two in the second derivative. -/
theorem moving_second {B B₁ : ℝ → V →L[ℝ] V →L[ℝ] V}
    {B₂ : V →L[ℝ] V →L[ℝ] V} {X Y X₁ Y₁ : ℝ → V} {X₂ Y₂ : V}
    (hB : HasDerivAt B (B₁ s) s) (hB₁ : HasDerivAt B₁ B₂ s)
    (hX : HasDerivAt X (X₁ s) s) (hX₁ : HasDerivAt X₁ X₂ s)
    (hY : HasDerivAt Y (Y₁ s) s) (hY₁ : HasDerivAt Y₁ Y₂ s) :
    HasDerivAt (fun t => B t (X t) (Y t))
      (B₁ s (X s) (Y s) + B s (X₁ s) (Y s) + B s (X s) (Y₁ s)) s ∧
    HasDerivAt (fun t => B₁ t (X t) (Y t) + B t (X₁ t) (Y t) + B t (X t) (Y₁ t))
      (B₂ (X s) (Y s) + (2:ℝ) • B₁ s (X₁ s) (Y s) + (2:ℝ) • B₁ s (X s) (Y₁ s) +
        B s X₂ (Y s) + (2:ℝ) • B s (X₁ s) (Y₁ s) + B s (X s) Y₂) s := by
  constructor
  · simpa only [_root_.add_apply] using ((hB.clm_apply hX).clm_apply hY)
  have h := (((hB₁.clm_apply hX).clm_apply hY).add
    ((hB.clm_apply hX₁).clm_apply hY)).add ((hB.clm_apply hX).clm_apply hY₁)
  simp only [_root_.add_apply] at h
  convert h using 1
  simp only [two_smul]
  abel

end MAKH.AB.Drift
