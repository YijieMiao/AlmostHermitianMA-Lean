module
public import DiniEndpoint.ABLLHorizontalCore
public import DiniEndpoint.ABDetLiftPenalty
public import DiniEndpoint.ABLLSize
/-! From the graph estimates to a contact for two consecutive solutions. -/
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

theorem ComparisonPoint.penalty_lift
    (h : ComparisonPoint n hw o F u v w f Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hp : DiskParameters p κ A C B H D G L U Q)
    (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ)
    (q : DiagonalGauge n J ωg v a₀ x) (hq : q.controls C₀)
    (hR : 0 ≤ R) (T₀ : Tx →L[ℝ] Tx) (hT : ‖T₀‖ ≤ R*‖z‖)
    (hsmall : L^3*β ≤ 1) :
    let c := fun y => cap p (maximum E p K P κ A C v) (phase E P κ A C v y)
    q.lift T₀ (fun a => (K/2)*‖a.2‖^2*base (I:=I₀) (penaltyAt L β c) x a.1) z ≤
      K*‖z‖^2*DiagonalGauge.penaltyConstant n (R+R₀) C₀ A (H+Real.exp (2*A*C))*
        (1+q.mass+q.energy (base (I:=I₀) v x)+gradCost B D*β/t) := by
  intro c
  have hP := zero_lt_one.trans_le h.original.positive
  have hK := hP.trans_le h.original.order
  have hβ := h.muPositive.trans_le h.majorant
  have hs := (radius_comparison hP hK hp.large hβ h.unitCost h.radius h.radiusEq h.cube).2
  have hf := h.scaleData hp.regularizer
  have hF : ContMDiff I₀ 𝓘(ℝ) 2 a₀ :=
    (hf.smooth.add ((h.jets.smooth.sub h.priorJets.smooth).div_const t)).of_le (by simp)
  have hB := zero_le_one.trans hp.regularizer
  have hD : 0 ≤ D := by linarith only [hp.regularizer,hp.jets,hp.height]
  have hH : 1 ≤ H := by linarith only [hp.height]
  have h₀ : 0 ≤ maximum E p K P κ A C v := by linarith only [h.active]
  have hc : 0 ≤ c x := by unfold c cap; positivity
  have hc' : c x ≤ H+Real.exp (2*A*C) := by
    apply le_trans (abs_le.mp (cap_size hp.exponent hH h₀ h.bound
      (phase_pos (E:=E) hP hp.kappa.1 A C v x).le)).2
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  have hh := (h.jets.phase_upper hP hp.kappa hp.amplitude x).2.1.trans
    (le_add_of_nonneg_left (zero_le_one.trans hH))
  have ht := h.positive
  have hL := hp.large
  have he : -(gradCost B D*β/t) ≤ mvfderiv I₀ a₀ x (mgradient I₀ v x)/P := by
    have ha := gradient_error h.jets h.priorJets h.priorJets hf hB hD h.muPositive
      h.majorant hs h.original.positive ht h.small ht le_rfl ⟨0,by simp⟩ x
    simpa only [mix,sub_zero,one_mul,zero_mul,add_zero] using ha
  have hr := hrg.geo.raw_nonneg
  have hRaw (X Y : Tx) : ‖TwoPoint.raw J x X Y‖ ≤ (R+R₀)*‖X‖*‖Y‖ :=
    (hrg.geo.raw x X Y).trans (by gcongr; exact le_add_of_nonneg_left hR)
  have hT' := hT.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr) (norm_nonneg _))
  exact q.lift_penalty hd hJ hw hg (zero_le_one.trans hrg.geo.cone) hrg.geo.curvature hq
    h.jets.smooth hF hP (h.jets.grad _) he hp.kappa.1 hrg.coeff.bounded hrg.coeff.amplitude
    hc hc' hh (by unfold gradCost; positivity) (by positivity) hsmall hK.le
    (add_nonneg hR hr) hRaw hT'

variable {S W : ℝ}

theorem ComparisonPoint.contact_of_graph [NeZero (finrank ℝ E)]
    (h : ComparisonPoint n hw o F u v w f Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hp : DiskParameters p κ A C B H D G L U Q)
    (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ) (hδ : P/K ≤ δ)
    (hgraph : GraphBounds n hw G H r R) (hr : 0 < r) (hR : 1 ≤ R)
    (hβ : β < r) (ht : t ≤ μ) (hsmall : L^3*β ≤ 1)
    (hU : horizontalSize n A C H B D G R R₀ C₀ ≤ U)
    (hZ : diffCost p A C H B D G+2*L*U ≤ Z)
    (hm : mixCost R R D G H L A C ≤ Z) (hf' : fibreCost R G H L U ≤ Z)
    (hS : G ≤ S) (hW : 4+Real.exp (2*A*C) ≤ W)
    (hQ : Q ≤ Z) (hZ' : 2*L*U ≤ Z)
    (hc : U*(1/L+√μ)+U/L ≤ coercion κ C₀) :
    let m := maximum E p K P κ A C
    Nonempty (Contact (E × E) p S W L U Z (coercion κ C₀)
      (max (m u-m v) 0) (m v) (m w) β) := by
  obtain ⟨e,hf,he⟩ := hgraph x
  obtain ⟨⟨P₀,hg'⟩,T₀,hT,hl⟩ := he z ((h.scales hp).2.1.trans_lt hβ)
  obtain ⟨q,hq⟩ := hrg.geo.gauge _ _ h.current x
  have h₁ := hl p o F u v w f Ω T B K P κ A C D t μ β ρ L U Q X h hp hsmall q
  have hR' := zero_le_one.trans hR
  have h₂ := h.penalty_lift hd hJ hg hp hrg q hq hR' T₀ hT hsmall
  unfold horizontalSize at hU
  simp only [max_le_iff] at hU
  exact h.contact hp hr hf hg' hR' hR' hm hf' hS hW hQ hZ' hc
    (h.horizontal_core hd hJ hg hp hrg hδ q hq hr hf hR' T₀ hT ht hU.2.1 hU.1
      hU.2.2.1 hU.2.2.2 hZ h₁ h₂)

end MAKH.AB.Auxiliary
