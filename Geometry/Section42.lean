module
public import DiniEndpoint.ABAUXPathDiff
/-!
# Section 4.2. Gradient and weighted eigenvalue inequalities

The proof at the endpoint only needs the lower bound Y ≥ 1/8 in the
positive term of the weighted estimate. Here the full factor Y is
retained. The parameter of the equation is the actual scale t. The
two preceding solutions are mixed as on the continuation paths.
The column energies use the real pair (X, JX) in place of a complex
unit vector. All frame bounds come from the given smooth geometry.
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

private theorem scalar_diff_weighted {l m z Y V d : ℝ}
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
theorem Regime.weighted_eigenvalue [NeZero (finrank ℝ E)]
    (hrg : Regime n hw p κ ε₀ A C B H D G R₀ C₀ B₀ δ)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (ho : Original E o P K C) (hδ : P/K ≤ δ)
    (ht : 0 < t) (ht' : t ≤ 1) (hμ : 0 < μ)
    (hu : JetBound E o u P K C D G t μ) (hw' : JetBound E o w P K C D G t μ)
    (hv : JetBound E o v P K C D G t μ) (hf : ScaleData E F f (2*B) t μ)
    (h₀ : topScale E u ≤ 1+H*K) (h₂ : topScale E w ≤ 1+H*K)
    (h₃ : topScale E v ≤ 1+H*K)
    (s : UnitSeg) (hg' : g = fun y => mix (u y) (w y) s)
    (hX : ‖X‖ = 1) (hh : 1/8 ≤ score p K v (phase E P κ A C v) x X)
    (hmax : ∀ Y : TangentSpace I₀ x, ‖Y‖ = 1 → score p K v (phase E P κ A C v) x Y ≤
      score p K v (phase E P κ A C v) x X)
    (hvol : LogVolume n hw v (fun y => f y+(v y-g y)/t)) :
    let m := maximum E p K P κ A C
    let Y := score p K v (phase E P κ A C v) x X
    ∃ (q : DiagonalGauge n J ωg v (fun y => f y+(v y-g y)/t) x), q.controls C₀ ∧
      ∃ a, ContDiffAt ℝ ∞ a 0 ∧ supports (I:=I₀) (x:=x) p K v (phase E P κ A C v) X a ∧
      κ/(8*C₀)*Y*(q.mass+q.energy (base (I:=I₀) v x)+TauCeti.Manifold.hessian I₀ v x X X/P) +
        (Y - mix (m u) (m w) s - diffCost p A C H B D G*(μ+√(K*t*μ/P)))/t ≤ q.L a := by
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
  have hsm : ContDiffAt ℝ ∞ a 0 := by
    have hr := (d.support_smooth (moving_smooth hv.smooth N.pos N.smooth)).div_const K
    have hpos' : 0 < d.support (moving v N.frame) 0 / K := by
      rw [d.support_zero,hl']
      exact div_pos hpos hK
    have hc := ((contDiffAt_const (x:=(0:TangentSpace I₀ x)) (c:=(p:ℝ))).mul
      (base_smooth (phase_smooth hv.smooth P κ A C) x).contDiffAt).exp
    refine (hc.mul (hr.pow p)).congr_of_eventuallyEq ?_
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hpos')] with y hy
    exact congrArg (fun m => Real.exp (p * base (I:=I₀) (phase E P κ A C v) x y) * m^p)
      (max_eq_left (le_of_lt hy))
  refine ⟨a,hsm,ha,?_⟩
  have hlow' := lower_hess_f hf ht le_rfl x X hX
  have he' := gradient_error hv hu hw' hf (zero_le_one.trans hrg.regularizer)
    hD hμ hm h₁ ho.positive ht ht' ht le_rfl s x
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
  have hfinal := scalar_diff_weighted hk hrg.regularizer hD hμ hm ht (ho.positive.trans hl)
    hh hhi hprev hdf
  rw [← le_sub_iff_add_le',div_le_iff₀ ht]
  linarith only [hfinal]


/-- Choose the geometric constants before the solutions. The temporary upper
bound on the current Hessian is the continuity barrier of Section 4.4.
The preceding solutions satisfy the comparison and maximum bounds from
previous steps. The proof derives all row, frame, curvature, first derivative
and full Hessian bounds used by the weighted estimate. -/
theorem weighted_eigenvalue_from_geometry
    (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (B C : ℝ) (hB : 1 ≤ B) :
    ∃ (p : ℕ) (κ A H δ c L : ℝ),
      1 < p ∧ 0 < κ ∧ 1 ≤ A ∧ 2 ≤ H ∧ 0 < δ ∧ 0 < c ∧ 0 ≤ L ∧
      ∀ (o F u w v f : M → ℝ) (P K t μ : ℝ) (s : UnitSeg)
        (x : M) (X : TangentSpace I₀ x),
      Original E o P K C → LogVolume n hw o F → P/K ≤ δ →
      0 < t → t ≤ 1 → 0 < μ → μ+(t*μ/(P/K))^(1/3:ℝ) ≤ δ →
      ScaleData E F f (2*B) t μ →
      Preceding n hw o u p P K κ A C H B t μ →
      Preceding n hw o w p P K κ A C H B t μ →
      LogVolume n hw v (fun y => f y+(v y-mix (u y) (w y) s)/t) →
      topScale E v ≤ 1+H*K → ‖X‖ = 1 →
      1/8 ≤ score p K v (phase E P κ A C v) x X →
      (∀ Y : TangentSpace I₀ x, ‖Y‖ = 1 → score p K v (phase E P κ A C v) x Y ≤
        score p K v (phase E P κ A C v) x X) →
      let m := maximum E p K P κ A C
      let Y := score p K v (phase E P κ A C v) x X
      ∃ (q : DiagonalGauge n J ωg v (fun y => f y+(v y-mix (u y) (w y) s)/t) x)
        (a : TangentSpace I₀ x → ℝ), ContDiffAt ℝ ∞ a 0 ∧
        supports (I:=I₀) (x:=x) p K v (phase E P κ A C v) X a ∧
        c*Y*(q.mass+q.energy (base (I:=I₀) v x)+TauCeti.Manifold.hessian I₀ v x X X/P) +
          (Y - mix (m u) (m w) s - L*(μ+√(K*t*μ/P)))/t ≤ q.L a := by
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  obtain ⟨p,κ,ε₀,A,H,D,G,R₀,C₀,B₀,δ,hrg⟩ := regime hd hn hJ hw hg hB C
  obtain ⟨hp,hk,_,_,_,hcost⟩ := hrg.bounds
  have hk' := hrg.coeff.positive
  have hc := zero_lt_one.trans_le hrg.geo.cone
  refine ⟨p,κ,A,H,δ,κ/(8*C₀),diffCost p A C H B D G,hrg.coeff.power,
    hk',hrg.coeff.amplitude,hrg.height,hrg.positive,by positivity,hcost,?_⟩
  intro o F u w v f P K t μ s x X ho hi hδ ht ht' hμ hb hf hu hw' hv htop hX hh hmax
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  obtain ⟨_,_,h2,h3⟩ := hrg.scales hP hK ht ht' hμ rfl hb
  have hj (l : M → ℝ) (h : Preceding n hw o l p P K κ A C H B t μ) :
      JetBound E o l P K C D G t μ ∧ topScale E l ≤ 1+H*K := by
    obtain ⟨g,hg'⟩ := h.volume
    have htt := (below_barrier hg'.1 hp hK hP hk.1 hrg.height h.bound).le
    refine ⟨?_,htt⟩
    rw [hrg.jets] at h3 ⊢
    refine hrg.top o l g P K C t μ ho hg' ht hμ htt ?_ h2 h3
    intro y
    exact (h.close y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) ht.le) hμ.le)
  obtain ⟨hu',htu⟩ := hj u hu
  obtain ⟨hw'',htw⟩ := hj w hw'
  have hclose (y) : |mix (u y) (w y) s-o y| ≤ 2*B*t*μ := by
    rw [show mix (u y) (w y) s-o y = mix (u y-o y) (w y-o y) s by unfold mix; ring]
    exact mix_abs s (hu.close y) (hw'.close y)
  have hv' : JetBound E o v P K C D G t μ := by
    rw [hrg.jets] at h3 ⊢
    refine hrg.top o v _ P K C t μ ho hv ht hμ htop ?_ h2 h3
    intro y
    refine (one_step hd hJ ht hv hi hf.close hclose y).trans ?_
    linarith only [show 0 ≤ B*t*μ by positivity]
  obtain ⟨q,_,a,hsm,ha,hle⟩ := hrg.weighted_eigenvalue hd hJ hg ho hδ ht ht' hμ
    hu' hw'' hv' hf htu htw htop s rfl hX hh hmax hv
  exact ⟨q,a,hsm,ha,hle⟩

end MAKH.AB.Auxiliary

namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "b" => base (I:=I₀)
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

/-- Exact cancellation in the gradient inequality before taking absolute values.
Each real column contributes two frame terms and a curvature contraction via
Cov.errFirst. The remaining differential is the covariant derivative of the
polarized drift, applied to u. No bounds on the geometry enter this identity. -/
theorem DiagonalGauge.bochner_residual (Q : DiagonalGauge n J ωg u F x)
    (hJ : IsComplexField J) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (i : Fin n) :
    let U := grad hu x
    let f := Scalar.of_global hu x
    let X := Q.fx i
    let Y := Q.fy hJ i
    let Z := polar hJ X X
    2 * ((deriv (Q.curve (U.val x)) 0 i i).re -
      (Q.op (b (speed E u) x) i / 2 - (Q.rowSize i)^2)) =
      errFirst f U X X + errFirst f U Y Y + (diff (cov U Z) f).val x := by
  intro U f X Y Z
  have hb := Q.bochner_entry hJ hu i
  have he := (Q.real_derivatives hJ hg hu U i i).1
  dsimp only at hb he
  rw [first_mixed,first_mixed,third_symm,third_symm _ (Q.fy hJ i),Cov.diff_diff,
    hess_comm _ U] at he
  unfold Z f Y X U at *
  linarith only [he,hb]

/-- The gradient inequality in Section 4.2, in the notation of the auxiliary
equation. The geometric constant precedes the scale, datum and solution.
The diagonal frame is obtained from the prescribed logarithmic volume. -/
theorem gradient_inequality [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P t : ℝ) (f v w : M → ℝ) (x : M),
      0 < P → 0 < t → ContMDiff I₀ 𝓘(ℝ) 2 f → ContMDiff I₀ 𝓘(ℝ) 2 w →
      Auxiliary.LogVolume n hw v (fun y => f y + (v y - w y)/t) →
      ‖mvfderiv I₀ v x‖ ≤ 2*√P →
      ∃ Q : DiagonalGauge n J ωg v (fun y => f y + (v y - w y)/t) x,
        let U := mgradient I₀ v x
        Q.S - C * P * Q.mass - 2 * |mvfderiv I₀ f x U| -
          2 * |mvfderiv I₀ v x U - mvfderiv I₀ w x U|/t ≤ Q.L (b (speed E v) x) ∧
        ∀ i, Q.W (b (speed E v) x) i ≤ 16 * P * (Q.rowSize i)^2 := by
  obtain ⟨R,C,B,hgeo⟩ := uniform_geo hd hJ hw hg
  have hC := zero_lt_one.trans_le hgeo.cone
  refine ⟨DiagonalGauge.speedConstant C,by unfold DiagonalGauge.speedConstant; positivity,?_⟩
  intro P t f v w x hP ht hf hw' hv hdu
  obtain ⟨Q,hQ⟩ := hgeo.gauge v _ hv x
  refine ⟨Q,?_,Q.W_speed hv.1 hP hdu⟩
  let U := mgradient I₀ v x
  let G := fun y => f y + (v y - w y)/t
  have hv' : ContMDiff I₀ 𝓘(ℝ) 2 v := hv.1.of_le (by simp)
  have hG : ContMDiff I₀ 𝓘(ℝ) 2 G := hf.add ((hv'.sub hw').div_const t)
  have hbound := Q.L_speed hd hJ hw hg hC.le hgeo.curvature hQ hv.1 hG hP hdu
    (e:=-(mvfderiv I₀ G x U/P)) (neg_neg _).le
  rw [mul_neg,sub_neg_eq_add] at hbound
  have hdG : mvfderiv I₀ G x U =
      mvfderiv I₀ f x U + (mvfderiv I₀ v x U - mvfderiv I₀ w x U)/t := by
    have he : G = f+t⁻¹ • (v-w) := by
      ext y
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,G,div_eq_mul_inv]
      ring
    have hs : ContMDiff I₀ 𝓘(ℝ) 2 (t⁻¹ • (v-w)) :=
      (contMDiff_const (c:=t⁻¹) (I':=𝓘(ℝ))).smul (hv'.sub hw')
    rw [he,mvfderiv_add (hf.mdifferentiable (by simp) x) (hs.mdifferentiable (by simp) x),
      TauCeti.mvfderiv_const_smul_field,mvfderiv_sub (hv'.mdifferentiable (by simp) x)
        (hw'.mdifferentiable (by simp) x),_root_.add_apply,_root_.smul_apply,
      _root_.sub_apply,smul_eq_mul]
    ring
  rw [hdG] at hbound
  have ha := neg_abs_le (mvfderiv I₀ f x U)
  have hb := div_le_div_of_nonneg_right (neg_abs_le (mvfderiv I₀ v x U - mvfderiv I₀ w x U)) ht.le
  have hc := (le_div_iff₀ hP).mp hbound
  field_simp at hc
  field_simp at hb ⊢
  linarith only [hc,mul_le_mul_of_nonneg_right ha ht.le,hb]

end MAKH.AB
