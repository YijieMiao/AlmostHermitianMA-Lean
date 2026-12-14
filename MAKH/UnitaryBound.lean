module

public import MAKH.UnitaryAlong
public import MAKH.GeoTripleCLM
public import MAKH.GeoPathParallelLip

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000


/-- The first radial derivative in the parallel frame is bounded by C times speed. -/
theorem first_nabla_bound [CompactSpace M] [IsRiemannianManifold I₀ M]
    (J : EndField E M) (hJ : IsComplexField J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : M} {r : ℝ} (_hxy : dist x y < r)
    (_hn : ∀ p : M, IsNormalDomain I₀ M p (ball 0 r))
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)}
    (_hP : Transport (x:=x) (I:=I₀) (segment I₀ r x y) P)
    (A D : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x)
    (_ha : ∀ t ∈ Icc (0:ℝ) 1, ∀ X Y, ⟪A t X,Y⟫=⟪J (segment I₀ r x y t) (P t X),P t Y⟫)
    (_hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ X Y, ⟪D t X,Y⟫ =
      ⟪nablaJ J (segment I₀ r x y t) (curveVelocity I₀ (segment I₀ r x y) t) (P t X),P t Y⟫),
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivWithinAt A (D t) (Icc 0 1) t ∧ ‖D t‖ ≤ C * dist x y := by
  obtain ⟨C,hC,hb⟩ := estimate_uniform (smoothPair_j J hJ)
  refine ⟨C,hC,?_⟩
  intro x y r hxy hn P hP A D ha hd t ht
  let γ := segment I₀ r x y
  have hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ t :=
    ((isGeodesicCurveOnFrom_maximalGeodesic x
      (riemannianLog I₀ M x (ball 0 r) y)).isGeodesicCurveOn.contMDiffAt_infty
        (isOpen_geodesicInterval.mem_nhds (short_interval hn hxy ht))).mdifferentiableAt
          (by simp)
  have h (X Y : TangentSpace I₀ x) := nablaJ_along J hJ hγ (fun s => P s X) (fun s => P s Y)
    (((hP t ht).2 X).1.mdifferentiableAt (by simp)) (((hP t ht).2 Y).1.mdifferentiableAt
      (by simp)) ((hP t ht).2 X).2 ((hP t ht).2 Y).2
  constructor
  · apply clm_derivative_of_inner (D:=D)
    intro X Y
    rw [hd t ht]
    exact (h X Y).hasDerivWithinAt.congr_of_mem (fun s hs => ha s hs X Y) ht
  · apply clm_norm_of_inner (by positivity)
    intro X Y hX hY
    rw [hd t ht]
    have hx := (hP t ht).2 X
    have hy := (hP t ht).2 Y
    obtain ⟨d,he,hd'⟩ := hb _ γ t rfl hγ (fun s ↦ P s X) (fun s ↦ P s Y)
      (hx.1.mdifferentiableAt (by simp)) (hy.1.mdifferentiableAt (by simp)) hx.2 hy.2
      ((hP.norm ht X).trans_le hX) ((hP.norm ht Y).trans_le hY)
    have hsp : ‖curveVelocity I₀ γ t‖ = dist x y := segment_speed hn hxy ht
    exact ((congrArg norm ((h X Y).unique he)).trans_le hd').trans_eq (by rw [hsp])

end MAKH.GeoPath
