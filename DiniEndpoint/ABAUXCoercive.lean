module
public import DiniEndpoint.ABAUXScalarDiff
public import DiniEndpoint.ABLLMaximum
public import DiniEndpoint.ABCap
/-!
# Coercivity at high scoring directions on the manifold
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

theorem Regime.coercive_at [NeZero (finrank ℝ E)]
    (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (ho : Original E o P K C) (hδ : P/K ≤ δ)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r ≤ t) (hμ : 0 < μ)
    (hm : μ ≤ β) (h₁ : √(K*t*μ) ≤ √P*β)
    (hu : JetBound E o u P K C D G t μ) (hw' : JetBound E o w P K C D G t μ)
    (hv : JetBound E o v P K C D G t μ) (hf : ScaleData E F f (2*B) t μ)
    (h₀ : topScale E u ≤ 1+H*K) (h₂ : topScale E w ≤ 1+H*K)
    (h₃ : topScale E v ≤ 1+H*K)
    (s : UnitSeg) (hg' : g = fun y => mix (u y) (w y) s)
    (hX : ‖X‖ = 1) (hh : 1/8 ≤ score p K v (phase E P κ A C v) x X)
    (hmax : ∀ Y : TangentSpace I₀ x, ‖Y‖ = 1 → score p K v (phase E P κ A C v) x Y ≤
      score p K v (phase E P κ A C v) x X)
    (q : DiagonalGauge n J ωg v (fun y => f y+(v y-g y)/r) x) (hq : q.controls C₀) :
    let m := maximum E p K P κ A C
    ∃ a, supports (I:=I₀) (x:=x) p K v (phase E P κ A C v) X a ∧
      r*coercion κ C₀*(q.mass+q.energy (base (I:=I₀) v x)+TauCeti.Manifold.hessian I₀ v x X X/P) +
        score p K v (phase E P κ A C v) x X - mix (m u) (m w) s -
          diffCost p A C H B D G*β ≤ r*q.L a := by
  intro m
  subst g
  obtain ⟨hp,hk,hA,hD,_,_⟩ := hrg.bounds
  let W := hrg.coeff
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  obtain ⟨h₄,h₅,h₆⟩ := hv.phase_upper hP hk hA x
  have hlow := weight_lower (l:=TauCeti.Manifold.hessian I₀ v x X X) hp hK h₆ hh
  obtain ⟨hl,hsmall,herr⟩ := hrg.high _ _ _ _ ho.positive ho.order hδ hlow h₄ h₅
  have hpos := hP.trans_le hl
  obtain ⟨N⟩ := normal_exists (I:=I₀) x
  obtain ⟨d,he,_,ha⟩ := score_spectrum hv.smooth (phase_smooth hv.smooth P κ A C) hp hK N hX hh hmax
  have hl' : d.l d.k = TauCeti.Manifold.hessian I₀ v x X X := by rw [← d.eval,he,moving_center hv.smooth N.smooth.1]
  let a := fun y => weight p (d.support (moving v N.frame) y/K)
    (base (I:=I₀) (phase E P κ A C v) x y)
  refine ⟨a,ha,?_⟩
  have hlow' := lower_hess_f hf hr hr' x X hX
  have he' := gradient_error hv hu hw' hf (zero_le_one.trans hrg.regularizer)
    hD hμ hm h₁ ho.positive ht ht' hr hr' s x
  have hdf := q.high_diff hd hJ hw hg hrg.geo hq (hf.smooth.of_le (by simp))
    hv.smooth ((smooth_mix hu.smooth hw'.smooth s).of_le (by simp)) N d ho.positive
    (by rw [hl']; exact hl) (hv.grad x) hK W.positive W.bounded W.quadratic W.eps W.epsSmall
    W.energy W.amplitude W.mass W.exponent h₄ (by rw [hl']; exact hsmall)
    (by rw [hl']; exact herr) (μ:=2*B*μ) (by rw [he]; exact hlow') he'
  dsimp only at hdf
  have ha' := ha.2.1
  dsimp only at ha'
  rw [hl',he,ha',(mix_jet hu.smooth hw'.smooth s x X).2] at hdf
  have hprev := previous_mix s (compare_prior (p:=p) hv hu hP ho.order hrg.hessian hD hA hk
    ht' hm hμ.le h₁ hrg.height h₀ hX hpos) (compare_prior (p:=p) hv hw' hP ho.order
      hrg.hessian hD hA hk ht' hm hμ.le h₁ hrg.height h₂ hX hpos)
  have hhi := upper_weight p ((div_le_iff₀ hK).mpr
    (show TauCeti.Manifold.hessian I₀ v x X X ≤ H*K by linarith only [h₃,(top_attained hv.smooth).2 x X hX]))
    (by linarith only [hrg.height]) h₆
  exact scalar_diff hk hrg.geo.cone hrg.regularizer hD hμ hm hr (ho.positive.trans hl)
    (add_nonneg (add_nonneg q.mass_ge_zero (q.energy_ge_zero _)) (div_pos hpos hP).le)
    hh hhi hprev hdf

end MAKH.AB.Auxiliary
