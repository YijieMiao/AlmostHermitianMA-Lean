module
public import DiniEndpoint.ABAUXCoercive

/-!
# The horizontal term at the contact point
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

variable {p N j : ℕ} {o F w l : M → ℝ} {Ω : ℝ → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ t μ β : ℝ}

variable {R₀ C₀ B₀ ε₀ r : ℝ} {x : M} {X z : TangentSpace 𝓘(ℝ,E) x}
open OrbitCenter Largest
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000

variable {ρ : ℝ} {data : ℝ → M → ℝ}

theorem top_of_score [NeZero (finrank ℝ E)] (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hp : 0 < p) (hK : 0 < K) (hP : 0 < P) (hk : 0 ≤ κ) (hH : 2 ≤ H)
    (hm : maximum E p K P κ A C u ≤ H) : topScale E u ≤ 1+H*K := by
  obtain ⟨x,X,hX,he⟩ := (top_attained hu).1
  have hh := upper_from_score (v:=u) hp hK hP hk (by linarith : 1 ≤ H)
    (fun y Y hY => ((max_attained hu p K P κ A C).2.1 y Y hY).trans hm) x X
  rw [hX,one_pow,mul_one,he] at hh
  linarith only [hh]

theorem ComparisonPoint.scaleData
    (h : ComparisonPoint n hw o F u v w data Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hB : 1 ≤ B) : ScaleData E F (data t) (2*B) t μ := by
  have ht : t ∈ Ioc 0 T := ⟨h.positive,by linarith only [h.top,h.positive]⟩
  have he : B*mu Ω t ≤ 2*B*μ := by
    rw [← h.cost]
    linarith only [mul_nonneg (zero_le_one.trans hB) h.muPositive.le]
  refine ⟨h.reg.smooth t ht,fun y => (h.reg.close t ht y).trans he,?_,?_⟩
  · intro y Y hY
    have hv := (mvfderiv I₀ (data t) y).le_opNorm Y
    rw [hY,mul_one,Real.norm_eq_abs] at hv
    exact (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)).trans
      ((h.reg.gradient _ ht _).trans he)
  · intro y Y hY
    have hv := (hessianSup_le_iff_unit (h.reg.smooth t ht) (hessianSup_nonneg
      (h.reg.smooth t ht))).mp le_rfl y Y hY
    exact (mul_le_mul_of_nonneg_left hv h.positive.le).trans ((h.reg.hess t ht).trans he)

theorem ComparisonPoint.coercive
    (h : ComparisonPoint n hw o F u v w data Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hpar : DiskParameters p κ A C B H D G L U Q)
    (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ) (hδ : P/K ≤ δ)
    (q : DiagonalGauge n J ωg v (fun y => data t y+(v y-u y)/t) x) (hq : q.controls C₀) :
    let m := maximum E p K P κ A C
    ∃ a, supports (I:=I₀) (x:=x) p K v (phase E P κ A C v) X a ∧
      t*coercion κ C₀*(q.mass+q.energy (base (I:=I₀) v x)) -
        (max (m u-m v) 0 + (diffCost p A C H B D G + 2*L*U)*β) ≤ t*q.L a := by
  intro m
  have hn : 0 < finrank ℝ E := by
    have htop := h.peak.unit
    by_contra! hle
    have hf : finrank ℝ (TangentSpace I₀ x) = 0 := by
      rw [TauCeti.finrank_tangentSpace]
      omega
    have : Subsingleton (TangentSpace I₀ x) := Module.finrank_zero_iff.mp hf
    rw [Subsingleton.elim X 0,norm_zero] at htop
    norm_num at htop
  have : NeZero (finrank ℝ E) := ⟨hn.ne'⟩
  have hP := zero_lt_one.trans_le h.original.positive
  have hK := hP.trans_le h.original.order
  obtain ⟨hp,hk,hA,hD,hc,_⟩ := hrg.bounds
  have hU : 0 ≤ U := by linarith only [hpar.geometry,hD]
  have hL := zero_lt_one.trans_le hpar.large
  have hs := (radius_comparison hP hK hpar.large (h.muPositive.trans_le h.majorant)
    h.unitCost h.radius h.radiusEq h.cube).2
  have hu := top_of_score h.priorJets.smooth hp hK hP hk.1 hpar.height h.priorBound
  have hv := top_of_score h.jets.smooth hp hK hP hk.1 hpar.height h.bound
  have hmax (Y : TangentSpace I₀ x) (hY : ‖Y‖ = 1) :
      score p K v (phase E P κ A C v) x Y ≤ score p K v (phase E P κ A C v) x X :=
    le_of_add_le_add_right (h.peak.maximum x Y z hY h.peak.interior.le)
  let s : UnitSeg := ⟨0,by simp⟩
  have heq : u = fun y => mix (u y) (u y) s := by simp [s,mix]
  obtain ⟨a,ha,hineq⟩ := hrg.coercive_at hd hJ hg h.original hδ h.positive h.small h.positive
    le_rfl h.muPositive h.majorant hs h.priorJets h.priorJets h.jets
    (h.scaleData hpar.regularizer) hu hu hv s heq h.peak.unit h.peak.high hmax q hq
  have he : mix (m u) (m u) s = m u := by simp [s,mix]
  have hl := weight_lower (l:=hessian I₀ v x X X) hp hK (h.jets.phase_upper hP hk hA x).2.2 h.peak.high
  have hpos := (mul_pos (ratio_pos A C) hK).le.trans hl
  refine ⟨a,ha,?_⟩
  rw [show mix (maximum E p K P κ A C u) (maximum E p K P κ A C u) s =
    maximum E p K P κ A C u from he] at hineq
  unfold m
  linarith only [hineq,h.peak.touch,le_max_left
    (maximum E p K P κ A C u-maximum E p K P κ A C v) 0,
    mul_le_mul_of_nonneg_left h.majorant (by positivity : 0 ≤ 2*L*U),
    mul_nonneg (mul_pos h.positive hc).le (div_nonneg hpos hP.le)]

end MAKH.AB.Auxiliary
