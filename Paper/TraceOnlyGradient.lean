module

public import MAKH.GeoPathGlobal
public import MAKH.OrbitTransportPoint
public import MAKH.TraceWindowGlobal

@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint MAKH.Intrinsic
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.TraceForward

/- The prescribed-trace argument only needs a Lipschitz estimate. We prove
it directly by reflecting one radial direction at a maximum of the
two-point difference. The other direction of the complex line is
transported with an O(distance) error. No modulus of F enters. -/
private def cost (a d : ℝ) := d - a*d^2

private lemma cost_deriv (a : ℝ) : deriv (cost a) = fun d => 1-2*a*d := by
  ext d
  convert ((hasDerivAt_id' d).sub (((hasDerivAt_id' d).pow 2).const_mul a)).deriv using 1
  · rfl
  · norm_num
    ring

private lemma cost_second (a d : ℝ) : deriv (deriv (cost a)) d = -2*a := by
  rw [cost_deriv]
  convert (((hasDerivAt_id' d).const_mul (2*a)).const_sub 1).deriv using 1
  ring

private theorem lipschitz_of_exclusion {X : Type*} [MetricSpace X] [CompactSpace X]
    {φ : X → ℝ} {a S L C : ℝ} (ha : 0 < a) (hS : 0 < S) (hL : 0 < L)
    (has : 4*a*S ≤ 1) (hc : C < L*(S/2))
    (hφ : Continuous φ) (hb : ∀ z, -C ≤ φ z ∧ φ z ≤ 0)
    (hex : ∀ x y : X, 0 < dist x y → dist x y < S →
      IsLocalMax (score φ (fun _ => Real.exp 0) (cost a) L S) (x,y) → False) :
    ∀ x y, |φ x - φ y| ≤ L * dist x y := by
  have hscore : Continuous (score φ (fun _ => Real.exp 0) (cost a) L S) := by
    unfold score cost
    fun_prop
  have hu (x y : X) : φ y - φ x ≤ L*dist x y := by
    by_contra! h
    have hψ : cost a (min (dist x y) S) ≤ dist x y :=
      (sub_le_self _ (mul_nonneg ha.le (sq_nonneg _))).trans (min_le_left _ _)
    have hz : 0 < score φ (fun _ => Real.exp 0) (cost a) L S (x,y) := by
      simp only [score,Real.exp_zero,mul_one,sub_pos]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hψ hL.le) h
    obtain ⟨⟨u,v⟩,_,hmax⟩ := isCompact_univ.exists_isMaxOn ⟨(x,y),trivial⟩ hscore.continuousOn
    have hv := hz.trans_le (hmax (mem_univ (x,y)))
    simp only [score,Real.exp_zero,mul_one,sub_pos] at hv
    have hpos : 0 < dist u v := dist_pos.mpr (by
      intro he
      rw [he, dist_self, min_eq_left hS.le] at hv
      simp [cost] at hv)
    have hsmall : dist u v < S := by
      by_contra! hlarge
      rw [min_eq_right hlarge] at hv
      have hlow : S/2 ≤ cost a S := by
        unfold cost
        nlinarith only [hS,mul_le_mul_of_nonneg_right has hS.le]
      linarith only [hv,hc,(hb u).1,(hb v).2,mul_le_mul_of_nonneg_left hlow hL.le]
    exact hex u v hpos hsmall (hmax.isLocalMax univ_mem)
  exact fun x y => abs_sub_le_iff.mpr ⟨by simpa only [dist_comm y x] using hu y x,hu x y⟩

private lemma transverse_bound {a d C K L t c δ : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hd' : d ≤ 1) (hK : 0 < K) (ht : 0 ≤ t) (ht' : t ≤ L)
    (hc : 0 ≤ c) (hc' : c ≤ C*d) :
    t/d*c^2 + (-2*a * L-t/d)*δ^2 + 4 * K*t*d*(1^2+1^2) ≤ (C ^ 2+8 * K) * L := by
  have htd : t*d ≤ L := (mul_le_of_le_one_right ht hd').trans ht'
  have hm : t/d*c^2 ≤ C ^ 2 * L := calc
    _ ≤ t/d*(C*d)^2 := by gcongr
    _ = C ^ 2*(t*d) := by field_simp
    _ ≤ C ^ 2 * L := by gcongr
  have hneg : -2*a * L-t/d ≤ 0 := by
    have hL := ht.trans ht'
    have : 0 ≤ 2*a * L := by positivity
    linarith only [this,div_nonneg ht hd.le]
  linarith only [hm,mul_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg δ),
    mul_le_mul_of_nonneg_left htd hK.le]


variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 150000

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

/-- The Lipschitz bound of §6.1 uses only the fixed geometry, a bound on
the log density and the prescribed complex trace. No continuity modulus,
real Hessian estimate or auxiliary equation is required. -/
theorem gradient_of_prescribed_trace (hd : finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (A T : ℝ) :
    ∃ G : ℝ, 0 < G ∧ ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T → ∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G := by
  obtain ⟨C₀,hC₀,hbound⟩ := potential_bounds hd hJ hw hχ A
  obtain ⟨κ,hκ,_,hwin⟩ := MAKH.Frozen.window_of_sup_trace hd hJ hw hχ A T
  obtain ⟨K,R,hK,hR,_,hcost⟩ := uniform_cost (I:=I₀) (M:=M)
  obtain ⟨B,hB,hraw⟩ := uniform_raw J hJ
  obtain ⟨C,hC,hpar⟩ := parallel_map_change (E:=V) (fun p X ↦ J p X) (smoothPair_j J hJ)
  let a := 1+C ^ 2+16 * K+2*B
  have ha : 0 < a := by unfold a; positivity
  let S := min R (min 1 (1/(4*a)))
  have hS : 0 < S := by unfold S; positivity
  have has : 4*a*S ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < 4*a)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨L,hL⟩ := exists_gt (max κ⁻¹ (C₀/(S/2)))
  have hκL := lt_of_le_of_lt (le_max_left _ _) hL
  have hL' := lt_trans (inv_pos.mpr hκ) hκL
  have hc := (div_lt_iff₀ (by positivity : 0 < S/2)).mp (lt_of_le_of_lt (le_max_right _ _) hL)
  have : IsContinuousRiemannianBundle V (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=V)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨G,hG,hg'⟩ := gradient_from_lipschitz (M:=M) (E:=V)
  refine ⟨1+L*G,by positivity,?_⟩
  intro φ F b τ hs hφ hF ht hτ x₀
  refine le_trans (hg' φ L hL'.le (hs.1.mdifferentiable (by decide)) ?_ x₀)
    (le_add_of_nonneg_left zero_le_one)
  refine lipschitz_of_exclusion ha hS hL' has hc hφ.continuous (hbound _ _ _ hs hF) ?_
  intro x y hd₀ hdS hm
  obtain ⟨U,e,he,⟨r,P,hxy,hn,hP,h₀,h₁,_⟩,hv⟩ :=
    hcost x y hd₀ (hdS.trans_le (min_le_left _ _))
  have hj := hpar hxy hn hP h₀ h₁ e he.le
  have hUe := (U.norm_map e).trans he
  have isom (p : M) (X : TangentSpace I₀ p) : ‖J p X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hJ.2,map_neg,hw.2.1,neg_neg]
  let d := dist x y
  have hd₁ : d ≤ 1 := hdS.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have had : 4*a*d ≤ 1 := (mul_le_mul_of_nonneg_left hdS.le (by positivity : 0 ≤ 4*a)).trans has
  have hψ : 0 < cost a d := by
    unfold cost
    nlinarith only [show 0 < d from hd₀,mul_le_mul_of_nonneg_right had hd₀.le]
  let t := L*(1-2*a*d)
  have ht₀ : 0 ≤ t := mul_nonneg hL'.le (by linarith only [had])
  have ht₁ : t ≤ L := mul_le_of_le_one_right hL'.le (sub_le_self _ (by unfold d; positivity))
  have hv' (X Y : TangentSpace I₀ x) :
      mvfderiv I₀ φ y (U Y) - mvfderiv I₀ φ x X = t*(⟪e,Y⟫ - ⟪e,X⟫) ∧
      hessian I₀ φ y (U Y) (U Y) - hessian I₀ φ x X X ≤
        t/d*‖Y-X‖^2 + (-2*a * L-t/d)*(⟪e,Y⟫ - ⟪e,X⟫)^2 + 4 * K*t*d*(‖X‖^2+‖Y‖^2) := by
    have hvar := hv φ (fun _ => 0) (cost a) (L:=L) (S:=S) (l:=0) (b:=0)
      (D:=L*cost a d) (p:=d*(1-2*a*d)/cost a d) (q:=d^2*(-2*a)/cost a d)
      hs.1 hdS hL'.le contDiffAt_const (by unfold cost; fun_prop)
      (by simp) (by simp) (by rw [cost_deriv]) (by rw [cost_second])
      (div_nonneg (mul_nonneg hd₀.le (by linarith only [had])) hψ.le) hψ
      (by simp [d]) hm X Y
    dsimp only at hvar
    rw [(along_geodesic hs.1 X).1,(along_geodesic hs.1 X).2,
      (along_geodesic hs.1 (U Y)).1,(along_geodesic hs.1 (U Y)).2] at hvar
    simp only [zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero,one_mul] at hvar
    have hd' : 0 < d := hd₀
    constructor
    · refine hvar.1.trans ?_
      change _ / d * _ = _
      unfold t
      field_simp
    · refine hvar.2.trans_eq ?_
      change _ / d^2 * _ + _ = _
      unfold t
      field_simp
  obtain ⟨_,hx⟩ := hwin φ F b τ hs hφ hF ht hτ x e
  obtain ⟨hy,_⟩ := hwin φ F b τ hs hφ hF ht hτ y (U e)
  rw [center_bilinear hg,real_inner_self_eq_norm_sq,he,one_pow,mul_one] at hx
  rw [center_bilinear hg,real_inner_self_eq_norm_sq,hUe,one_pow,mul_one] at hy
  have hfx := MAKH.Orbit.form_diagonal hJ hg hs.1 x e
  have hfy := MAKH.Orbit.form_diagonal hJ hg hs.1 y (U e)
  rw [he] at hfx
  rw [hUe] at hfy
  -- Reflect e. The large negative curvature of the scalar cost appears here.
  have hr := (hv' e (-e)).2
  have hn₂ : ‖-e-e‖ = 2 := by
    rw [show -e-e = -(e+e) by abel,norm_neg,← two_smul ℝ,norm_smul,he]
    norm_num
  have hneg : hessian I₀ φ y (U (-e)) (U (-e)) = hessian I₀ φ y (U e) (U e) := by
    rw [map_neg,← neg_one_smul ℝ (U e),hessian_smul_left,hessian_smul_right]
    ring
  rw [hneg,hn₂,inner_neg_right,real_inner_self_eq_norm_sq,norm_neg,he] at hr
  have htd : t*d ≤ L := (mul_le_of_le_one_right ht₀ hd₁).trans ht₁
  have hrad : hessian I₀ φ y (U e) (U e) - hessian I₀ φ x e e ≤ (-8*a + 8 * K) * L := by
    linarith only [hr,mul_le_mul_of_nonneg_left htd hK.le]
  -- Transport Je. The transverse distance error is quadratic in the angle.
  have htr := (hv' (J x e) (U.symm (J y (U e)))).2
  rw [U.apply_symm_apply,U.symm.norm_map,isom,isom,hUe,he] at htr
  have htrans := htr.trans (transverse_bound ha hd₀ hd₁ hK ht₀ ht₁ (norm_nonneg _) hj)
  -- Evaluate the first variation on the two drift vectors.
  have hder := (hv' (raw J x e e) (U.symm (raw J y (U e) (U e)))).1
  rw [U.apply_symm_apply] at hder
  have habs (X : TangentSpace I₀ x) : |⟪e,X⟫| ≤ ‖X‖ := by
    simpa only [he,one_mul] using abs_real_inner_le_norm e X
  have hbx := (habs (raw J x e e)).trans (hraw x e e)
  have hby := habs (U.symm (raw J y (U e) (U e)))
  rw [U.symm.norm_map] at hby
  have hby' := hby.trans (hraw y (U e) (U e))
  rw [he,mul_one,mul_one] at hbx
  rw [hUe,mul_one,mul_one] at hby'
  have hdrift : mvfderiv I₀ φ y (raw J y (U e) (U e)) - mvfderiv I₀ φ x (raw J x e e) ≤
      L*(2*B) := by
    rw [hder]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp hbx).1,(abs_le.mp hby').2])
      ht₀ |>.trans (mul_le_mul_of_nonneg_right ht₁ (by positivity))
  unfold a at hrad
  linarith only [hx,hy,hfx,hfy,hrad,htrans,hdrift,hκL,hL',hκ,
    mul_nonneg hB hL'.le,mul_nonneg hK.le hL'.le,mul_nonneg (sq_nonneg C) hL'.le]

end MAKH.TraceForward
