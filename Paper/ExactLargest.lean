module
public import Paper.ExactSmooth

/-! Section 4.1. The logarithmic estimate only needs a real exponent p ≥ 1.
At a high point, a top direction has score at least 1/8 already at exponent
one. The auxiliary jet bound follows from the size and gradient estimates,
without any prescribed bound on the Hessian of the solution. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Front
open MAKH.AH MAKH.TwoPoint MAKH.ABDyadic MAKH.Profile MAKH.GeoPath MAKH.Intrinsic
open MAKH.OrbitCenter MAKH.AB.Largest MAKH.AB.Auxiliary
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 4096
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {κ ε₀ A C B : ℝ}
local notation "I₀" => 𝓘(ℝ,E)


/-- Lemma 4.1. The threshold is chosen before the temporary jet
constants D and G. The logarithmic loss B₀ is purely geometric. -/
theorem log_lower_support_ball
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hp : 0 < p) (hk : κ ∈ Icc 0 1) (hA : 0 ≤ A) (hε : ε₀ ∈ Ioc 0 1)
    (C : ℝ) :
    ∃ B₀ δ : ℝ, 1 ≤ B₀ ∧ 0 < δ ∧
    ∀ (o F f v w : M → ℝ) (P K t μ D G B : ℝ) (x : M) (X : TangentSpace I₀ x),
      1 ≤ P → P ≤ K → P/K ≤ δ → 0 < t →
      Auxiliary.JetBound E o v P K C D G t μ → ScaleData E F f (2*B) t μ →
      ContMDiff I₀ 𝓘(ℝ) 2 w → LogVolume n hw v (fun y => f y+(v y-w y)/t) →
      ‖X‖ = 1 → 1/8 ≤ score p K v (phase E P κ A C v) x X →
      (∀ Y : TangentSpace I₀ x, ‖Y‖ = 1 → score p K v (phase E P κ A C v) x Y ≤
        score p K v (phase E P κ A C v) x X) →
      let l := hessian I₀ v x X X
      let ε := ε₀ / Real.exp (A*(C-v x))
      ∃ (q : DiagonalGauge n J ωg v (fun y => f y+(v y-w y)/t) x)
        (a : TangentSpace I₀ x → ℝ), (∃ r : ℝ, 0 < r ∧
          ContDiffOn ℝ ∞ a (Metric.ball 0 r) ∧ ∀ z ∈ Metric.ball 0 r, 0 < a z) ∧
        a 0 = l ∧ 0 < l ∧
        (∀ z, ∃ Y : TangentSpace I₀ (riemannianExp I₀ M x z), ‖Y‖ = 1 ∧
          a z ≤ hessian I₀ v (riemannianExp I₀ M x z) Y Y) ∧
        let b := fun y => Real.log (a y);
        -4*ε*q.energy b - l⁻¹*(∑ i, q.W b i) - B₀/ε*q.mass +
          (1-hessian I₀ w x X X/l-2*B*μ/l)/t ≤ q.L b := by
  obtain ⟨R,C₀,B₀,geo⟩ := uniform_geo hd hJ hw hg
  let U := Real.exp (2*A*C)
  let L := max 1 ((2+R)*U/ε₀)
  have hL : 1 ≤ L := le_max_left _ _
  have hL' := zero_lt_one.trans_le hL
  refine ⟨B₀,ratio A C/L,geo.bone,div_pos (ratio_pos _ _) hL',?_⟩
  intro o F f v w P K t μ D G B x X hP hpk hr ht hv hf hw' hvol hX hh hmax l ε
  have hp' := zero_lt_one.trans_le hP
  have hK := hp'.trans_le hpk
  obtain ⟨hlow,hup,hφ⟩ := hv.phase_upper hp' hk hA x
  have hl := weight_lower (l:=l) hp hK hφ hh
  have hPL : P*L ≤ l := ((div_le_div_iff₀ hK hL').mp hr).trans hl
  have hpl : P ≤ l := (le_mul_of_one_le_right hp'.le hL).trans hPL
  have hsmall : 3/2+√P*R ≤ ε*l := by
    have hs : √P ≤ P := Real.sqrt_le_iff.mpr ⟨hp'.le,by nlinarith only [hP]⟩
    have hz : (2+R)*U/ε₀ ≤ L := le_max_right _ _
    have h₁ : 3/2+√P*R ≤ P*(2+R) := by
      linarith only [hP,mul_le_mul_of_nonneg_right hs geo.raw_nonneg]
    unfold ε
    rw [div_mul_eq_mul_div,le_div_iff₀ (zero_lt_one.trans_le hlow)]
    have hR := geo.raw_nonneg
    refine (mul_le_mul h₁ hup (by linarith) (by positivity)).trans ?_
    unfold U at hz
    linarith only [mul_le_mul_of_nonneg_right hPL hε.1.le,
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hε.1).mp hz) hp'.le]
  obtain ⟨q,hq⟩ := geo.gauge _ _ hvol x
  obtain ⟨N⟩ := normal_exists (I:=I₀) x
  obtain ⟨d,he,_,_⟩ := score_spectrum hv.smooth (phase_smooth hv.smooth P κ A C)
    hp hK N hX hh hmax
  have hl' : d.l d.k = l := by rw [← d.eval,he,moving_center hv.smooth N.smooth.1]
  let a := d.support (moving v N.frame)
  have hzero : a 0 = l := d.support_zero.trans hl'
  have hpos := hp'.trans_le hpl
  have hsm : ContDiffOn ℝ ∞ a (Metric.ball 0 N.radius) :=
    d.support_on_frame_ball hv.smooth N.smooth
  have hlim := (hsm.contDiffAt (Metric.ball_mem_nhds _ N.pos)).continuousAt
  have hne : ∀ᶠ z in 𝓝 (0:TangentSpace I₀ x), z ∈ Metric.ball 0 N.radius ∧ 0 < a z :=
    Filter.Eventually.and (Metric.ball_mem_nhds _ N.pos : ∀ᶠ z in 𝓝 (0:TangentSpace I₀ x),
      z ∈ Metric.ball 0 N.radius) (hlim.eventually (lt_mem_nhds (hzero.symm ▸ hpos)))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hne
  refine ⟨q,a,⟨r,hr,hsm.mono (fun _ h => (hr' h).1),fun _ h => (hr' h).2⟩,
    hzero,hpos,?_,?_⟩
  · intro z
    obtain ⟨Y,hY,hy⟩ := d.support_le z
    refine ⟨N.frame z Y,by simpa using hY,?_⟩
    rw [moving_eq hv.smooth] at hy
    exact hy
  · have he' : 0 < ε := div_pos hε.1 (Real.exp_pos _)
    have he'' : ε ≤ 1 := (div_le_one (Real.exp_pos _)).mpr (hε.2.trans hlow)
    have hlog := q.high_log_estimate hd hJ hw hg (hf.smooth.of_le (by simp)) hv.smooth
      hw' N d hP (by rw [hl']; exact hpl) (hv.grad x) geo.raw_nonneg (geo.raw x)
      geo.large hq geo.curvature geo.slope he' he'' (by rw [hl']; exact hsmall)
      (μ:=2*B*μ) (by rw [he]; exact lower_hess_f hf ht le_rfl x X hX) geo.high
    dsimp only at hlog
    rw [hl',he] at hlog
    exact hlog.2.2

theorem log_lower_support_real_exponent
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hk : κ ∈ Icc 0 1) (hA : 0 ≤ A) (hε : ε₀ ∈ Ioc 0 1)
    (C : ℝ) :
    ∃ B₀ δ : ℝ, 1 ≤ B₀ ∧ 0 < δ ∧
    ∀ (p : ℝ) (F f v w : M → ℝ) (P K t μ B : ℝ) (x : M) (X : TangentSpace I₀ x),
      1 ≤ p → 1 ≤ P → P ≤ K → P/K ≤ δ → 0 < t →
      (∀ y, |v y| ≤ C) → (∀ y, ‖mvfderiv I₀ v y‖ ≤ 2*√P) →
      ScaleData E F f (2*B) t μ →
      ContMDiff I₀ 𝓘(ℝ) 2 w → LogVolume n hw v (fun y => f y+(v y-w y)/t) →
      ‖X‖ = 1 →
      (∀ Y : TangentSpace I₀ x, ‖Y‖ = 1 → hessian I₀ v x Y Y ≤ hessian I₀ v x X X) →
      let l := hessian I₀ v x X X
      let ε := ε₀ / Real.exp (A*(C-v x))
      1/8 ≤ (Real.exp (phase E P κ A C v x) * max (l/K) 0)^p →
      ∃ (q : DiagonalGauge n J ωg v (fun y => f y+(v y-w y)/t) x)
        (a : TangentSpace I₀ x → ℝ), (∃ r : ℝ, 0 < r ∧
          ContDiffOn ℝ ∞ a (Metric.ball 0 r) ∧ ∀ z ∈ Metric.ball 0 r, 0 < a z) ∧
        a 0 = l ∧ 0 < l ∧
        (∀ z, ∃ Y : TangentSpace I₀ (riemannianExp I₀ M x z), ‖Y‖ = 1 ∧
          a z ≤ hessian I₀ v (riemannianExp I₀ M x z) Y Y) ∧
        let b := fun y => Real.log (a y);
        -4*ε*q.energy b - l⁻¹*(∑ i, q.W b i) - B₀/ε*q.mass +
          (1-hessian I₀ w x X X/l-2*B*μ/l)/t ≤ q.L b := by
  obtain ⟨B₀,δ,hB,hδ,h⟩ := log_lower_support_ball hd hJ hw hg (p:=1) one_pos hk hA hε C
  refine ⟨B₀,δ,hB,hδ,?_⟩
  intro p F f v w P K t μ B x X hp hP hpk hr ht hval hgrad hf hw' hv hX hmax l ε hhigh
  have hK := (zero_lt_one.trans_le hP).trans_le hpk
  let H := hessianSup (E:=E) v/K
  have hj : Auxiliary.JetBound E v v P K C 0 H t μ := by
    refine ⟨hv.1,hval,hgrad,?_,?_,?_⟩
    · exact le_of_eq (div_mul_cancel₀ _ hK.ne').symm
    · intro y
      simp
    · intro y
      simp [ContinuousLinearMap.opNorm_zero]
  apply h v F f v w P K t μ 0 H B x X hP hpk hr ht hj hf hw' hv hX
  · let z := Real.exp (phase E P κ A C v x)*max (l/K) 0
    have hz : 0 ≤ z := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    have h₁ : 1/8 ≤ z := by
      rcases le_total z 1 with hle|hge
      · exact hhigh.trans ((Real.rpow_le_rpow_of_exponent_ge' hz hle zero_le_one hp).trans_eq
          (Real.rpow_one z))
      · exact (by norm_num : (1:ℝ)/8 ≤ 1).trans hge
    simpa only [score,weight,Nat.cast_one,one_mul,pow_one] using h₁
  · intro Y hY
    simp only [score,weight,Nat.cast_one,one_mul,pow_one]
    exact mul_le_mul_of_nonneg_left
      (max_le_max (div_le_div_of_nonneg_right (hmax Y hY) hK.le) le_rfl)
      (Real.exp_pos _).le

end MAKH.AB.Front
