module

public import DiniEndpoint.ABCriterion
public import DiniEndpoint.ABLocalCOne
public import DiniEndpoint.ABRescaleChart

/-! Realization of the cutoff sequence from the scaled chart errors. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Mollify MAKH.Frozen MAKH.AB

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} {i₀ : Fin n}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R ε L K r₀ r C : ℝ} {Ω : ℝ → ℝ} {u : M → ℝ} {b : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

theorem ChartErrors.cutoffs {d : chartDiagonal J ωg u o i₀} (p : ChartErrors d Ω R ε L)
    (hd : finrank ℝ E = 2*n) (hn : 2 ≤ n) (hJ : IsComplexField J)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hs : solution n hw hχ u 0 b)
    (hL : 1 ≤ L)
    (hlog : DerivativeBounds (logIncrementMap (1 : Matrix (Fin n) (Fin n) ℂ)) r C)
    (hR : R ∈ Ioc 0 r₀) (hε : 0 < ε) (hf : Fits E o R)
    (hv : ∀ z ∈ closedBall (chartAt E o o) R,
      (entries (inFrame J o z) (inFrameForm χ o z) d.v).det ≠ 0)
    (hδ : ∀ i, ε * Ω (radius R i) ∈ Icc 0 1)
    (hβ : ∀ i, L * weight Ω R ε i ≤ min r (1/16))
    (hδ' : ∀ i, L * (ε * Ω (radius R i)) ≤ min r (1/16))
    (hamp : 5*C*L^2 * ε * Ω R * (1 + 16*R/9) ≤ K)
    (hmod : 5*C*L^2 * ε * (2 + 16*R/9) ≤ 1) :
    ∃ Z : Cutoffs n hw hχ K r₀ Ω o, ∃ H : ℝ, ∀ i x,
      |Z.U i x| + ‖mfderiv I₀ 𝓘(ℝ) (Z.U i) x‖ ≤ H := by
  let j := inFrame J o (chartAt E o o)
  let B := potentialForm u (inFrame J) (atCenter ωg) o
  let Q := d.model (stretch n Ω R ε) (shrink n Ω R ε)
  let U := normalized u o R Q
  have hm (i : ℕ) := zero_lt_one.trans_le (mass_interval hδ i).1
  have hj : ∀ X, j (j X) = -X := frame_square hJ o (mem_extChartAt_target o)
  have hsk := potentialForm_skew u (inFrame J) _ o (center_skew hw o)
  have ht := potentialForm_type u (inFrame J) _ o hj (center_type hw o)
  have hq : ∀ i, ContDiff ℝ ∞ (Q i) := d.toPlane.smooth _ _
  have ha := p.positive hd hJ hw hR.1 hf hm
    (fun i => (le_min_iff.mp (hβ i)).2) (fun i => (le_min_iff.mp (hδ' i)).2)
  obtain ⟨A,h0,hA,hsA,hloc,_⟩ := normalized_data hd hJ hR.1 hf hu hs hq ha
  let v := p.toScaled hd hJ hR.1 hf hv h0 hA
  have hd' : DerivativeBounds (logIncrementMap (diagonalForm (fun _ : Fin n => 1))) r C := by
    rw [diagonal_one]
    exact hlog
  have hb₁ (i : ℕ) := (le_min_iff.mp (hβ i)).1
  have hd₁ (i : ℕ) := (le_min_iff.mp (hδ' i)).1
  have hC := hlog.bound
  have hc : 0 ≤ ‖B‖ * ‖j‖ / 2 := by positivity
  have hbound := normalized_bound hR.1 hf hu hq hc
    (d.toPlane.size hsk hj ht (hs.2.2.1 o) n hδ)
  have haxis := normalized_axis hR.1 hf u d.unit (d.toPlane.axis_value hsk hj
    (stretch n Ω R ε) (shrink n Ω R ε))
  have hp : d.P d.w ≠ 0 := ((d.toPlane.on_axis hsk hj).1).trans_ne one_ne_zero
  let Z : Cutoffs n hw hχ K r₀ Ω o := {
    U := U
    A := A
    g := v.g
    e := v.e
    w := d.w
    P := d.P
    R := R
    ε := ε
    γ := d.γ
    C := 5*C*L^2
    H := 4*R*(‖B‖ * ‖j‖ / 2)
    b := b
    unit := d.unit
    nonzero := ⟨d.w,hp⟩
    scale := hR
    small := hε
    leading := d.pos
    bound := by positivity
    delta := by simpa [radius] using (hδ 0).2
    amplitude := hamp
    modulus := hmod
    solved := hA
    smooth := normalized_smooth hR.1 hf hu hq
    smoothData := hsA
    potential := hbound
    localized := hloc
    correction := haxis
    center := model_center hJ hR.1 hf hu hs d.toPlane hδ
    logs := v.logs hn hm hR.1 hL hd' hb₁ hd₁
    annulus := fun x y _ i => (v.estimate hR.1 hL hd' hb₁ hd₁ i x y).1
    remainder := fun x y _ i => (v.estimate hR.1 hL hd' hb₁ hd₁ i x y).2 }
  exact ⟨Z,d.toPlane.uniform_C1 riemannian_chart_distance hR.1 hf n hδ hu⟩

end MAKH.ABSharp
