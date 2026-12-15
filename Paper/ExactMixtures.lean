module
public import Paper.ExactSmooth
public import DiniEndpoint.ABDetLiftScalar
/-! Section 4.2 for an arbitrary finite family of preceding functions.
All constants are chosen before the family and its coefficients. -/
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

variable {ι : Type*} [Fintype ι] {θ : ι → ℝ} {l₀ : ι → M → ℝ}

def blend (θ : ι → ℝ) (l₀ : ι → M → ℝ) := fun y => ∑ i, θ i * l₀ i y

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem blend_jet (θ : ι → ℝ) (hu : ∀ i, ContMDiff I₀ 𝓘(ℝ) ∞ (l₀ i)) :
    ContMDiff I₀ 𝓘(ℝ) ∞ (blend θ l₀) ∧
    ∀ (x : M) (X : TangentSpace I₀ x),
    mvfderiv I₀ (blend θ l₀) x X = ∑ i, θ i * mvfderiv I₀ (l₀ i) x X ∧
    hessian I₀ (blend θ l₀) x X X = ∑ i, θ i * hessian I₀ (l₀ i) x X X := by
  classical
  unfold blend
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨contMDiff_const,?_⟩
    intro x X
    rw [mvfderiv_const,hessian_const]
    exact ⟨rfl,rfl⟩
  | @insert i s hi ih =>
    let l := fun y => ∑ j ∈ s, θ j * l₀ j y
    have hs : ContMDiff I₀ 𝓘(ℝ) ∞ l := ih.1
    have ht : ContMDiff I₀ 𝓘(ℝ) ∞ (θ i • l₀ i) :=
      (contMDiff_const (c:=θ i) (I':=𝓘(ℝ))).smul (hu i)
    simp only [Finset.sum_insert hi]
    rw [show (fun y => θ i * l₀ i y + ∑ j ∈ s, θ j * l₀ j y) = θ i • l₀ i + l from rfl]
    refine ⟨ht.add hs,?_⟩
    intro x X
    rw [mvfderiv_add (ht.mdifferentiable (by simp) x) (hs.mdifferentiable (by simp) x),
      TauCeti.mvfderiv_const_smul_field,hessian_add I₀ (ht.of_le (by simp)) (hs.of_le (by simp)),
      hessian_smul I₀ _ ((hu i).of_le (by simp)),← (ih.2 x X).1,← (ih.2 x X).2]
    exact ⟨rfl,rfl⟩

private theorem blend_abs {z : ι → ℝ} {d k : ℝ} (ht : ∀ i, 0 ≤ θ i)
    (hs : ∑ i, θ i = 1) (h : ∀ i, |d - z i| ≤ k) : |d - ∑ i, θ i * z i| ≤ k := by
  calc
    _ = |∑ i, θ i * (d-z i)| := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
    _ ≤ ∑ i, θ i * k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul,abs_of_nonneg (ht i)]
      exact mul_le_mul_of_nonneg_left (h i) (ht i)
    _ = k := by rw [← Finset.sum_mul,hs,one_mul]

private theorem blend_prior {m z : ι → ℝ} {Y d l : ℝ} (ht : ∀ i, 0 ≤ θ i)
    (hs : ∑ i, θ i = 1) (h : ∀ i, Y-m i-d ≤ p*Y*(1-z i/l)) :
    Y-(∑ i, θ i * m i)-d ≤ p*Y*(1-(∑ i, θ i * z i)/l) := by
  calc
    _ = ∑ i, θ i * (Y-m i-d) := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul]
    _ ≤ ∑ i, θ i * (p*Y*(1-z i/l)) := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h i) (ht i)
    _ = _ := by
      simp_rw [mul_left_comm (θ _) (p*Y),← Finset.mul_sum,mul_sub,mul_one,
        ← mul_div_assoc,Finset.sum_sub_distrib,← Finset.sum_div,hs]
      ring

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem gradient_error_blend (hv : JetBound E o v P K C D G t μ)
    (hu : ∀ i, JetBound E o (l₀ i) P K C D G t μ)
    (hf : ScaleData E F f (2*B) t μ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hμ : 0 < μ)
    (hβ : μ ≤ β) (hsmall : √(K*t*μ) ≤ √P*β) (hP : 1 ≤ P)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r ≤ t)
    (htheta : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1) (x : M) :
    -(gradCost B D*β/r) ≤ mvfderiv I₀
      (fun y => f y+(v y-blend θ l₀ y)/r) x (mgradient I₀ v x)/P := by
  let F' := fun i y => f y+(v y-l₀ i y)/r
  have hsm (i) : ContMDiff I₀ 𝓘(ℝ) ∞ (F' i) :=
    hf.smooth.add ((hv.smooth.sub (hu i).smooth).div_const r)
  have he : (fun y => f y+(v y-blend θ l₀ y)/r) = blend θ F' := by
    ext y
    simp only [blend,F',mul_add,← mul_div_assoc,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_mul,hsum,one_mul]
  let X := mgradient I₀ v x
  rw [he,((blend_jet θ hsm).2 x X).1,Finset.sum_div]
  calc
    _ = ∑ i, θ i * -(gradCost B D*β/r) := by rw [← Finset.sum_mul,hsum,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_div_assoc (θ i)]
      apply mul_le_mul_of_nonneg_left _ (htheta i)
      let s : UnitSeg := ⟨0,le_rfl,zero_le_one⟩
      have h := gradient_error hv (hu i) (hu i) hf hB hD hμ hβ hsmall hP ht ht' hr hr' s x
      simpa only [mix,s,sub_zero,one_mul,zero_mul,add_zero] using h

private theorem scalar_diff_weighted_blend {l m z Y V d : ℝ}
    (hκ : κ ∈ Icc 0 1) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hμ : 0 < μ) (hβ : μ ≤ β) (hr : 0 < r) (hl : 1 ≤ l)
    (hY : 1/8 ≤ Y) (hY' : Y ≤ Real.exp (p*phaseBound A C)*H^p)
    (hprev : Y-m-drift p H (phaseBound A C)*phaseConstant G (2*D) A C*β ≤
      p*Y*(1-z/l))
    (hφ : κ/(8*C₀)*Y*V +
      p*Y*((1-z/l-2*B*μ/l)/r - κ*(2*(gradCost B D*β/r))) ≤ d) :
    r*(κ/(8*C₀)*Y*V) + Y-m-diffCost p A C H B D G*β ≤ r*d := by
  have h₀ := hμ.trans_le hβ
  have hp : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hκ₀ := hκ.1
  have hgc : 0 ≤ gradCost B D := by unfold gradCost; positivity
  have hY₀ : 0 ≤ Y := (by norm_num : (0:ℝ) ≤ 1/8).trans hY
  have h₂ : 2*B*μ/l+κ*(2*(gradCost B D*β)) ≤ (2*B+2*gradCost B D)*β := by
    have he := (div_le_self (by positivity : 0 ≤ 2*B*μ) hl).trans
      (mul_le_mul_of_nonneg_left hβ (by positivity))
    linarith only [he,mul_le_of_le_one_left
      (by positivity : 0 ≤ 2*(gradCost B D*β)) hκ.2]
  have h₃ := (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hp hY₀)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY' hp) (by positivity))
  have h₄ := mul_le_mul_of_nonneg_left hφ hr.le
  rw [show r*(κ/(8*C₀)*Y*V + p*Y*((1-z/l-2*B*μ/l)/r - κ*(2*(gradCost B D*β/r)))) =
    r*(κ/(8*C₀)*Y*V) + p*Y*(1-z/l) - p*Y*(2*B*μ/l+κ*(2*(gradCost B D*β))) by
      field_simp; ring] at h₄
  unfold diffCost
  linarith only [hprev,h₃,h₄]

/-- Equation (4.5) for the weighted top eigenvalue with the error μ + E(t).
The original temporary estimates and the prescribed volume equation suffice.
The proof constructs the controlled diagonal gauge and the smooth lower support.
The factor in front of Y is fixed before the auxiliary scale and the solution. -/
theorem Regime.finite_weighted_eigenvalue [NeZero (finrank ℝ E)]
    (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (ho : Original E o P K C) (hδ : P/K ≤ δ)
    (ht : 0 < t) (ht' : t ≤ 1) (hμ : 0 < μ)
    (hu : ∀ i, JetBound E o (l₀ i) P K C D G t μ)
    (hv : JetBound E o v P K C D G t μ) (hf : ScaleData E F f (2*B) t μ)
    (h₀ : ∀ i, topScale E (l₀ i) ≤ 1+H*K)
    (h₃ : topScale E v ≤ 1+H*K)
    (htheta : ∀ i, 0 ≤ θ i) (hsum : ∑ i, θ i = 1) (hg' : g = blend θ l₀)
    (hX : ‖X‖ = 1) (hh : 1/8 ≤ score p K v (phase E P κ A C v) x X)
    (hmax : ∀ Y : TangentSpace I₀ x, ‖Y‖ = 1 → score p K v (phase E P κ A C v) x Y ≤
      score p K v (phase E P κ A C v) x X)
    (hvol : LogVolume n hw v (fun y => f y+(v y-g y)/t)) :
    let m := maximum E p K P κ A C
    let Y := score p K v (phase E P κ A C v) x X
    ∃ (q : DiagonalGauge n J ωg v (fun y => f y+(v y-g y)/t) x), q.controls C₀ ∧
      ∃ a, (∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ a (Metric.ball 0 r)) ∧ supports (I:=I₀) (x:=x) p K v (phase E P κ A C v) X a ∧
      κ/(8*C₀)*Y*(q.mass+q.energy (base (I:=I₀) v x)+TauCeti.Manifold.hessian I₀ v x X X/P) +
        (Y - (∑ i, θ i * m (l₀ i)) - diffCost p A C H B D G*(μ+√(K*t*μ/P)))/t ≤ q.L a := by
  intro m Y
  subst g
  obtain ⟨hp,hk,hA,hD,_,_⟩ := hrg.bounds
  let W := hrg.coeff
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  obtain ⟨q,hq⟩ := hrg.geo.gauge v _ hvol x
  refine ⟨q,hq,?_⟩
  have hm : μ ≤ μ+√(K*t*μ/P) := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have h₁ : √(K*t*μ) ≤ √P*(μ+√(K*t*μ/P)) := by
    rw [Real.sqrt_div (by positivity : 0 ≤ K*t*μ),mul_add,mul_div_cancel₀ _ (Real.sqrt_pos.2 hP).ne']
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨h₄,h₅,h₆⟩ := hv.phase_upper hP hk hA x
  have hlow := weight_lower (l:=TauCeti.Manifold.hessian I₀ v x X X) hp hK h₆ hh
  obtain ⟨hl,hsmall,herr⟩ := hrg.high _ _ _ _ ho.positive ho.order hδ hlow h₄ h₅
  have hpos := hP.trans_le hl
  obtain ⟨N⟩ := normal_exists (I:=I₀) x
  obtain ⟨d,he,_,ha⟩ := score_spectrum hv.smooth (phase_smooth hv.smooth P κ A C) hp hK N hX hh hmax
  have hl' : d.l d.k = TauCeti.Manifold.hessian I₀ v x X X := by rw [← d.eval,he,moving_center hv.smooth N.smooth.1]
  let a := fun y => weight p (d.support (moving v N.frame) y/K)
    (base (I:=I₀) (phase E P κ A C v) x y)
  have hsm : ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ a (Metric.ball 0 r) := by
    let g := fun y => d.support (moving v N.frame) y/K
    have hreg : ContDiffOn ℝ ∞ g (Metric.ball 0 N.radius) :=
      (d.support_on_frame_ball hv.smooth N.smooth).div_const K
    have hpos' : 0 < g 0 := by
      unfold g
      rw [d.support_zero,hl']
      exact div_pos hpos hK
    have hlim := (hreg.contDiffAt (Metric.ball_mem_nhds _ N.pos)).continuousAt
    have hne : ∀ᶠ z in 𝓝 (0:TangentSpace I₀ x), z ∈ Metric.ball 0 N.radius ∧ 0 < g z :=
      Filter.Eventually.and (Metric.ball_mem_nhds _ N.pos : ∀ᶠ z in 𝓝 (0:TangentSpace I₀ x),
        z ∈ Metric.ball 0 N.radius) (hlim.eventually (lt_mem_nhds hpos'))
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hne
    have hc := ((contDiff_const (c:=(p:ℝ))).mul
      (base_smooth (phase_smooth hv.smooth P κ A C) x)).exp
    refine ⟨r,hr,(hc.contDiffOn.mul ((hreg.mono (fun _ h => (hr' h).1)).pow p)).congr ?_⟩
    intro y hy
    exact congrArg (fun m => Real.exp (p * base (I:=I₀) (phase E P κ A C v) x y) * m^p)
      (max_eq_left (hr' hy).2.le)
  refine ⟨a,hsm,ha,?_⟩
  have hlow' := lower_hess_f hf ht le_rfl x X hX
  have he' := gradient_error_blend hv hu hf (zero_le_one.trans hrg.regularizer)
    hD hμ hm h₁ ho.positive ht ht' ht le_rfl htheta hsum x
  have hj := blend_jet θ (fun i => (hu i).smooth)
  have hdf := q.high_diff hd hJ hw hg hrg.geo hq (hf.smooth.of_le (by simp))
    hv.smooth (hj.1.of_le (by simp)) N d ho.positive
    (by rw [hl']; exact hl) (hv.grad x) hK W.positive W.bounded W.quadratic W.eps W.epsSmall
    W.energy W.amplitude W.mass W.exponent h₄ (by rw [hl']; exact hsmall)
    (by rw [hl']; exact herr) (μ:=2*B*μ) (by rw [he]; exact hlow') he'
  dsimp only at hdf
  have ha' := ha.2.1
  dsimp only at ha'
  rw [hl',he,ha',(hj.2 x X).2] at hdf
  have hprev := blend_prior htheta hsum (fun i => compare_prior (p:=p) hv (hu i) hP ho.order
    hrg.hessian hD hA hk ht' hm hμ.le h₁ hrg.height (h₀ i) hX hpos)
  have hhi := upper_weight p ((div_le_iff₀ hK).mpr
    (show TauCeti.Manifold.hessian I₀ v x X X ≤ H*K by linarith only [h₃,(top_attained hv.smooth).2 x X hX]))
    (by linarith only [hrg.height]) h₆
  have hfinal := scalar_diff_weighted_blend hk hrg.regularizer hD hμ hm ht (ho.positive.trans hl)
    hh hhi hprev hdf
  rw [← le_sub_iff_add_le',div_le_iff₀ ht]
  linarith only [hfinal]


/-- The estimate for the reciprocal weight holds at every point, independently
of the multiplicity and size of the top eigenvalue. -/
theorem finite_reciprocal
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hk : κ ∈ Icc 0 (1/64)) (hA : 1 ≤ A) (C : ℝ) {D : ℝ} (hD : 0 ≤ D) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 < L ∧ ∀ (ι : Type*) [Fintype ι] (θ : ι → ℝ) (l₀ : ι → M → ℝ)
      (o F f v : M → ℝ) (P K t μ G : ℝ) (x : M),
      1 ≤ P → P ≤ K → 0 < t → t ≤ 1 → 0 < μ →
      Auxiliary.JetBound E o v P K C D G t μ → (∀ i, JetBound E o (l₀ i) P K C D G t μ) →
      (∀ i, 0 ≤ θ i) → ∑ i, θ i = 1 → ScaleData E F f (2*B) t μ →
      let data := fun y => f y+(v y-blend θ l₀ y)/t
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
  intro ι _ θ l₀ o F f v P K t μ G x hP hpk ht ht' hμ hv hu htheta hsum hf data hvol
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
  have he := gradient_error_blend hv hu hf hB hD hμ hb h₁ hP ht ht' ht le_rfl htheta hsum x
  have hdata : ContMDiff I₀ 𝓘(ℝ) 2 data := by
    unfold data
    exact (hf.smooth.add ((hv.smooth.sub (blend_jet θ (fun i => (hu i).smooth)).1).div_const t)).of_le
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

/-- Both estimates of Section 4.2 with the same weights. The exponent, the
weights and the coercivity constant are fixed before the temporary Hessian
bound. Each preceding function needs only the temporary Hessian estimate,
admissibility with a smooth volume equation and the comparison bound. -/
theorem finite_weighted_eigenvalue_from_geometry
    (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (B C : ℝ) (hB : 1 ≤ B) :
    ∃ (p : ℕ) (κ A c : ℝ),
      1 < p ∧ 0 < κ ∧ 1 ≤ A ∧ 0 < c ∧ ∀ H₀ : ℝ, 1 ≤ H₀ →
      ∃ δ L L' : ℝ, 0 < δ ∧ 0 ≤ L ∧ 0 < L' ∧
      ∀ (ι : Type*) [Fintype ι] (θ : ι → ℝ) (l₀ : ι → M → ℝ)
        (o F v f : M → ℝ) (P K t μ : ℝ) (x : M),
      Original E o P K C → LogVolume n hw o F → P/K ≤ δ →
      0 < t → t ≤ 1 → 0 < μ → μ+(t*μ/(P/K))^(1/3:ℝ) ≤ δ →
      ScaleData E F f (2*B) t μ →
      (∀ i, 0 ≤ θ i) → ∑ i, θ i = 1 →
      (∀ i, ∃ g, LogVolume n hw (l₀ i) g) →
      (∀ i y, |l₀ i y-o y| ≤ 2*B*t*μ) →
      (∀ i, topScale E (l₀ i) ≤ 1+H₀*K) →
      let data := fun y => f y+(v y-blend θ l₀ y)/t
      LogVolume n hw v data → topScale E v ≤ 1+H₀*K →
      (∃ q : DiagonalGauge n J ωg v data x,
        let a := base (I:=I₀) (phase E P κ A C v) x;
        -q.L a + 2*q.energy a ≤ L'*(1+q.mass+q.energy (base (I:=I₀) v x)) +
          L'*(μ+√(K*t*μ/P))/t) ∧
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
      1/8 ≤ score p K v (phase E P κ A C v) x X →
      (∀ Y : TangentSpace I₀ x, ‖Y‖ = 1 → score p K v (phase E P κ A C v) x Y ≤
        score p K v (phase E P κ A C v) x X) →
      let m := maximum E p K P κ A C
      let Y := score p K v (phase E P κ A C v) x X
      ∃ (q : DiagonalGauge n J ωg v data x)
        (a : TangentSpace I₀ x → ℝ), (∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ a (Metric.ball 0 r)) ∧
        supports (I:=I₀) (x:=x) p K v (phase E P κ A C v) X a ∧
        c*Y*(q.mass+q.energy (base (I:=I₀) v x)+TauCeti.Manifold.hessian I₀ v x X X/P) +
          (Y - (∑ i, θ i * m (l₀ i)) - L*(μ+√(K*t*μ/P)))/t ≤ q.L a := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  obtain ⟨R₀,C₀,B₀,hgeo⟩ := uniform_geo hd hJ hw hg
  obtain ⟨p,κ,ε₀,A,hcoeff⟩ := weights hgeo.bone
  obtain ⟨r,hr,hh⟩ := high_threshold n C hgeo.raw_nonneg hgeo.cone hgeo.bone hcoeff
  have hk := hcoeff.positive
  have hc := zero_lt_one.trans_le hgeo.cone
  refine ⟨p,κ,A,κ/(8*C₀),hcoeff.power,hk,hcoeff.amplitude,by positivity,?_⟩
  intro H₀ _
  let H := max H₀ (max 2 (initialBound p A C + 2))
  have h₀ : H₀ ≤ H := le_max_left _ _
  have hH : 2 ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨G,hG,htop₀,hj⟩ := top_estimate hd hn hJ hw hg hH hB
  let D := 2*(8*B)+H
  have hD : 0 < D := by unfold D; positivity
  let δ := min r (min 1 (1/D))
  have hs : δ ≤ min 1 (1/D) := min_le_right _ _
  have hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ := by
    refine ⟨hgeo,hcoeff,hB,hH,(le_max_right _ _).trans (le_max_right _ _),rfl,
      hG,htop₀,hj,by unfold δ; positivity,(le_min_iff.mp hs).1,?_,?_⟩
    · rw [mul_comm]
      exact (le_div_iff₀ hD).mp (le_min_iff.mp hs).2
    · exact fun P K l h hP hK hδ => hh P K l h hP hK (hδ.trans (min_le_left _ _))
  obtain ⟨L',hL',hrec⟩ := finite_reciprocal hd hJ hw hg ⟨hk.le,hcoeff.bounded⟩
    hcoeff.amplitude C hD.le (zero_le_one.trans hB)
  refine ⟨δ,diffCost p A C H B D G,L',hrg.positive,hrg.bounds.2.2.2.2.2,hL',?_⟩
  intro ι _ θ l₀ o F v f P K t μ x ho hi hδ ht ht' hμ hb hf htheta hsum hu hu' hu'' data hv htop
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  obtain ⟨_,_,h2,h3⟩ := hrg.scales hP hK ht ht' hμ rfl hb
  have hstep : 1+H₀*K ≤ 1+H*K :=
    add_le_add_right (mul_le_mul_of_nonneg_right h₀ hK.le) 1
  have hujet (i) : JetBound E o (l₀ i) P K C D G t μ := by
    obtain ⟨g,hg'⟩ := hu i
    refine hrg.top o (l₀ i) g P K C t μ ho hg' ht hμ ((hu'' i).trans hstep) ?_ h2 h3
    intro y
    exact (hu' i y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) ht.le) hμ.le)
  have hclose (y) : |blend θ l₀ y-o y| ≤ 2*B*t*μ := by
    rw [abs_sub_comm]
    exact blend_abs (z:=fun i => l₀ i y) htheta hsum fun i => by
      rw [abs_sub_comm]
      exact hu' i y
  have hv' : JetBound E o v P K C D G t μ := by
    refine hrg.top o v _ P K C t μ ho hv ht hμ (htop.trans hstep) ?_ h2 h3
    intro y
    refine (one_step hd hJ ht hv hi hf.close hclose y).trans ?_
    linarith only [show 0 ≤ B*t*μ by positivity]
  refine ⟨hrec ι θ l₀ o F f v P K t μ G x ho.positive ho.order ht ht' hμ hv' hujet
    htheta hsum hf hv,?_⟩
  intro X hX hscore hmax
  obtain ⟨q,_,a,hsm,ha,hle⟩ := hrg.finite_weighted_eigenvalue hd hJ hg ho hδ ht ht' hμ
    hujet hv' hf (fun i => (hu'' i).trans hstep) (htop.trans hstep) htheta hsum rfl hX hscore hmax hv
  exact ⟨q,a,hsm,ha,hle⟩

end MAKH.AB.Auxiliary
