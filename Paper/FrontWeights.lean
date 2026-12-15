module

public import DiniEndpoint
public import Mathlib.Util.AssertNoSorry

/-! Two pointwise estimates of Section 4. The first applies to any maximizing
unit vector at the point. The reciprocal estimate has no high-point condition. -/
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
theorem log_lower_support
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
        (a : TangentSpace I₀ x → ℝ), ContDiffAt ℝ ∞ a 0 ∧ a 0 = l ∧ 0 < l ∧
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
  refine ⟨q,d.support (moving v N.frame),
    d.support_smooth (moving_smooth hv.smooth N.pos N.smooth),
    d.support_zero.trans hl',hp'.trans_le hpl,?_,?_⟩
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

/-- Equation (4.6) with the actual scale error μ + √(Ktμ/P).
The point x is arbitrary, and the constant is fixed before the solutions. -/
theorem reciprocal_at_every_point
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hk : κ ∈ Icc 0 (1/64)) (hA : 1 ≤ A) (C : ℝ) {D : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ (o F f v u w : M → ℝ) (P K t μ G : ℝ) (s : UnitSeg) (x : M),
      1 ≤ P → P ≤ K → 0 < t → t ≤ 1 → 0 < μ →
      Auxiliary.JetBound E o v P K C D G t μ → Auxiliary.JetBound E o u P K C D G t μ →
      Auxiliary.JetBound E o w P K C D G t μ → ScaleData E F f (2*B) t μ →
      let data := fun y => f y+(v y-mix (u y) (w y) s)/t
      LogVolume n hw v data →
      ∃ q : DiagonalGauge n J ωg v data x,
        let a := base (I:=I₀) (phase E P κ A C v) x;
        -q.L a + 2*q.energy a ≤ L*(1+q.mass+q.energy (base (I:=I₀) v x)) +
          L*(μ+√(K*t*μ/P))/t := by
  obtain ⟨R,C₀,B₀,geo⟩ := uniform_geo hd hJ hw hg
  let U := Real.exp (2*A*C)
  let L := DiagonalGauge.penaltyConstant n 0 C₀ A U
  have hc := zero_le_one.trans geo.cone
  have ha := zero_le_one.trans hA
  have hl : 0 ≤ L := DiagonalGauge.penaltyConstant_nonneg hc ha (Real.exp_pos _).le
  have hg' : 0 ≤ gradCost B D := by unfold gradCost; positivity
  let L' := L+1+L*gradCost B D
  have hL : L ≤ L' := by unfold L'; linarith [mul_nonneg hl hg']
  have hL' : L*gradCost B D ≤ L' := by unfold L'; linarith
  refine ⟨L',by unfold L'; positivity,?_⟩
  intro o F f v u w P K t μ G s x hP hpk ht ht' hμ hv hu hw' hf data hvol
  have hp := zero_lt_one.trans_le hP
  have hK := hp.trans_le hpk
  obtain ⟨q,hq⟩ := geo.gauge _ _ hvol x
  refine ⟨q,?_⟩
  intro a
  let β := μ+√(K*t*μ/P)
  have hb : μ ≤ β := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hb' := hμ.trans_le hb
  have h₁ : √(K*t*μ) ≤ √P*β := by
    unfold β
    rw [Real.sqrt_div (by positivity : 0 ≤ K*t*μ),mul_add,mul_div_cancel₀ _ (Real.sqrt_pos.2 hp).ne']
    exact le_add_of_nonneg_left (by positivity)
  have he := gradient_error hv hu hw' hf hB hD hμ hb h₁ hP ht ht' ht le_rfl s x
  have hdata : ContMDiff I₀ 𝓘(ℝ) 2 data := by
    unfold data
    exact (hf.smooth.add ((hv.smooth.sub (smooth_mix hu.smooth hw'.smooth s)).div_const t)).of_le
      (by simp)
  obtain ⟨hlo,hup,_⟩ := hv.phase_upper hp ⟨hk.1,hk.2.trans (by norm_num)⟩ ha x
  have hφ := q.phase_lower hd hJ hw hg hc geo.curvature hq hv.smooth hdata hp
    (hv.grad x) he hk.1 A C
  have hψ := q.phase_energy hv.smooth hp (hv.grad x) κ A C
  have hmass := q.mass_ge_zero
  have hE := q.energy_ge_zero (base (I:=I₀) v x)
  have hmain := DiagonalGauge.penalty_scalar (R:=0) hc hp hk.1 hk.2 hA q.S_nonnegative
    hmass hE (by positivity) zero_le_one (hlo.trans hup) (zero_le_one.trans hlo)
    hup (d:=0) zero_le_one hφ hψ
  have hs : -q.L a + 2*q.energy a ≤ L*(1+q.mass+q.energy (base (I:=I₀) v x)+gradCost B D*β/t) := by
    dsimp only [a,L,U]
    linarith only [hmain]
  refine hs.trans ?_
  rw [mul_add L _ (_ / t), ← mul_div_assoc, ← mul_assoc L (gradCost B D) β]
  exact add_le_add (mul_le_mul_of_nonneg_right hL (by positivity))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hL' hb'.le) ht.le)

end MAKH.AB.Front

assert_no_sorry MAKH.AB.Front.log_lower_support
assert_no_sorry MAKH.AB.Front.reciprocal_at_every_point
#check MAKH.AB.Front.log_lower_support
#check MAKH.AB.Front.reciprocal_at_every_point
#print axioms MAKH.AB.Front.log_lower_support
#print axioms MAKH.AB.Front.reciprocal_at_every_point
