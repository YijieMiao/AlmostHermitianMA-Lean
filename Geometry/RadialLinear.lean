module
public import MAKH.GeoPathBlocks
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
public import MAKH.AccelExpansion
public import MAKH.AccelDifferential

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.Accel
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.AB.Section51

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "LC" => leviCivitaConnection I₀ M

/-- A quadratic remainder after radial identification determines the
covariant derivative at the zero section. -/
theorem derivative_of_radial_remainder {x : M} (z w : TangentSpace I₀ x)
    (c : ℝ → M) (V : ∀ s, TangentSpace I₀ (c s))
    (hc : ∀ s, c s = maximalGeodesic I₀ M x (s • z) 1)
    (hv : V 0 = 0) {K : ℝ}
    (h : ∀ᶠ s : ℝ in 𝓝 0,
      ∃ (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (s • z) t))
        (Z : TangentSpace I₀ x),
        Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (s • z)) P ∧
        (∀ u, P 0 u = u) ∧ P 1 Z = V s ∧ ‖Z‖ ≤ K * ‖s • z‖ ∧
        ‖Z - s • w‖ ≤ K * ‖s • z‖^2) :
    alongCurve LC c V 0 = w := by
  have hx : c 0 = x := by rw [hc,zero_smul,← riemannianExp_def,riemannianExp_zero]
  have hh := alongCurveWithin_eq_derivWithin_sectionCoord_of_eq_zero LC c V (s:=univ) hv
  rw [alongCurveWithin_univ,derivWithin_univ,hx] at hh
  suffices hder : HasDerivAt (sectionCoord ℝ (F:=E) c V x) (show E from w) 0 from hh.trans hder.deriv
  obtain ⟨A,hA,ha⟩ := chart_bound (E:=E) x
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp ha
  obtain ⟨R,hR,hn,_⟩ := exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
  have hs : ∀ᶠ s : ℝ in 𝓝 0, ‖s • z‖ < min r R :=
    ((continuousAt_id.smul continuousAt_const).norm).eventually
      (gt_mem_nhds (by simpa using lt_min hr hR : ‖(0:ℝ) • z‖ < min r R))
  let e := trivializationAt E (TangentSpace I₀) x
  let T := e.continuousLinearMapAt ℝ x
  let w0 : E := w
  have hl : ∀ᶠ s : ℝ in 𝓝 0, ‖sectionCoord ℝ (F:=E) c V x s - s • w0‖ ≤
      (A^3*K+A*K)*‖s • z‖^2 := by
    filter_upwards [hs,h] with s hs' h'
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs'
    obtain ⟨P,Z,hP,h₀,hZ,hb,hd⟩ := h'
    let γ := maximalGeodesic I₀ M x (s • z)
    have hg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ChartBound E x A (γ t) := by
      apply hr'
      rw [mem_ball,dist_comm,show γ t = riemannianExp I₀ M x (t • (s • z))
        from (riemannianExp_smul x (s • z) t).symm]
      apply (dist_riemannianExp_le (I:=I₀) x _).trans_lt
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt h₁
    have hi : Icc (0:ℝ) 1 ⊆ geodesicInterval I₀ M x (s • z) :=
      fun _ ht => (hn x).mem_geodesicInterval (mem_ball_zero_iff.mpr h₂) ht.1 ht.2
    have he {y : M} (Q : TangentSpace I₀ y) (hy : y = γ 1) (hq : P 1 Z = Q) :
        e.continuousLinearMapAt ℝ y Q = e.continuousLinearMapAt ℝ (γ 1) (P 1 Z) := by
      subst y; rw [hq]
    have hT : ‖T‖ ≤ A := ha.self_of_nhds.2.1
    have hlin := (T.le_opNorm (Z - s • w)).trans
      (mul_le_mul hT hd (norm_nonneg _) hA.le)
    rw [map_sub,map_smul] at hlin
    have htw : T w = w0 := continuousLinearMapAt_trivializationAt_self x w
    rw [htw] at hlin
    rw [sectionCoord_apply,he _ (hc s) hZ]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (T Z) _).trans ?_
    refine (add_le_add (coord_transport hA (s • z) hP h₀ hi hg Z) hlin).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A^3 * ‖s • z‖))
      (le_refl _)).trans_eq (by ring)
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  let B := (A^3*K+A*K)*‖z‖^2
  have hb : ∀ᶠ s : ℝ in 𝓝 0, B*‖s‖ < ε :=
    (continuousAt_const.mul continuousAt_id.norm).eventually
      (gt_mem_nhds (by simpa using hε : B*‖(0:ℝ)‖ < ε))
  filter_upwards [hl,hb] with s h₁ h₂
  have hzero : sectionCoord ℝ (F:=E) c V x 0 = 0 := by rw [sectionCoord_apply,hv,map_zero]
  simp only [hzero,sub_zero]
  refine h₁.trans ?_
  rw [norm_smul]
  exact le_trans (le_of_eq (by unfold B; ring : (A^3*K+A*K)*(‖s‖*‖z‖)^2 = B*‖s‖*‖s‖))
    (mul_le_mul_of_nonneg_right h₂.le (norm_nonneg _))

omit [CompactSpace M] [IsRiemannianManifold I₀ M] in
/-- The initial derivative of the acceleration for the concrete variation
exp_{exp_x(a X)} (s P_{a X} z). The transverse initial velocity is parallel. -/
theorem initial_acceleration {x : M} (X z : TangentSpace I₀ x)
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x X t)}
    (hp : Radial (x:=x) X P) :
    let G := fun a => maximalGeodesic I₀ M (maximalGeodesic I₀ M x X a) (P a z)
    let Y := fun s => acceleration LC (fun a => G a s) 0
    Y 0 = 0 ∧ alongCurve LC (G 0) Y 0 = -(LC).curvatureTensor x X z X := by
  intro G Y
  let c := maximalGeodesic I₀ M x X
  let W := fun (a s : ℝ) => curveVelocity I₀ (fun b => G b s) a
  have hbase : (fun a => G a 0) = c := funext fun a => maximalGeodesic_zero _ _
  have hc : G 0 0 = x := (congrFun hbase 0).trans (maximalGeodesic_zero _ _)
  have hX : W 0 0 = X := by
    unfold W
    rw [hbase]
    exact curveVelocity_maximalGeodesic_zero _ _
  have hz : curveVelocity I₀ (G 0) 0 = z :=
    (curveVelocity_maximalGeodesic_zero _ _).trans (hp.1 z)
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I₀ ∞
      (fun p : ℝ × ℝ => G p.1 p.2) (0,0) :=
    lifted_smooth (a:=c) (v:=fun a => P a z)
      (hp.2.self_of_nhds z).1 zero_mem_geodesicInterval
  have hswap : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I₀ ∞
      (fun p : ℝ × ℝ => G p.2 p.1) (0,0) :=
    hs.comp (0,0) (contMDiff_iff_contDiff.mpr
      (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.2,p.1))).contMDiffAt
  have hW : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I₀).tangent 2
      (fun p : ℝ × ℝ => TotalSpace.mk' E (G p.1 p.2) (W p.1 p.2)) (0,0) :=
    (hswap.contMDiffAt_curveVelocity_snd (m:=2) (f:=fun s a => G a s) (by simp)).comp
      (0,0) (contMDiff_iff_contDiff.mpr
        (by fun_prop : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.2,p.1))).contMDiffAt
  have : IsManifold I₀ (minSmoothness ℝ 2) M := IsManifold.of_le (n:=∞) (by simp)
  have htor : (LC).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I₀)
  have hnear : ∀ᶠ a : ℝ in 𝓝 0, alongCurve LC (G a) (W a) 0 = 0 := by
    have hd : ∀ᶠ a : ℝ in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I₀ (minSmoothness ℝ 2)
        (fun p : ℝ × ℝ => G p.1 p.2) (a,0) :=
      (continuousAt_id.prodMk_nhds continuousAt_const).eventually
        ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hs.of_le (by simp : minSmoothness ℝ 2 ≤ ∞)))
    filter_upwards [hd,hp.2] with a ha hpa
    refine (alongCurve_curveVelocity_comm _ htor (f:=G) (u:=a) (v:=0) ha).trans ?_
    have ht := alongCurve_congr_heq LC (γ:=fun q => G q 0)
      (fun q => curveVelocity I₀ (G q) 0) (δ:=c) (W:=fun q => P q z) (t:=a)
      (Eventually.of_forall fun q => congrFun hbase q)
      (Eventually.of_forall fun _ => heq_of_eq (curveVelocity_maximalGeodesic_zero _ _))
    exact (eq_of_heq ht).trans (hpa z).2
  have hcomm := alongCurve_alongCurve_sub_alongCurve_alongCurve LC (f:=G) (W:=W) hW
  rw [alongCurve_congr _ _ _ hnear,alongCurve_zero,zero_sub,neg_eq_iff_eq_neg] at hcomm
  constructor
  · unfold Y
    rw [hbase]
    exact acceleration_maximalGeodesic_eq_zero zero_mem_geodesicInterval
  · have hY : Y = fun r => alongCurve LC (fun q => G q r) (fun q => W q r) 0 := by
      funext r
      exact acceleration_def _ _ _
    rw [hY]
    refine hcomm.trans ?_
    have ht {q : M} (Z V : TangentSpace I₀ q) (he : q = x) (h₁ : Z = X) (h₂ : V = z) :
        - (LC).curvatureTensor q Z V Z = -(LC).curvatureTensor x X z X := by
      subst q; rw [h₁,h₂]
    exact ht _ _ hc hX hz

/-- Uniform acceleration estimate with the curvature contraction made
explicit. All constants precede the base point and both directions. -/
theorem curvature_expansion {B : ℝ} (hB : 0 < B) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 < K ∧ ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ ≤ B →
    ∀ z H : TangentSpace I₀ x, ‖z‖ ≤ ρ → ‖H‖ ≤ B →
    ∀ P, Radial (x:=x) X P →
    ∀ S, Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x z) S →
    (∀ W, S 0 W = W) → ∀ Z, S 1 Z =
      acceleration LC (Accel.endpoint x X P z H) 0 →
      ‖Z‖ ≤ K*‖z‖ ∧ ‖Z + (LC).curvatureTensor x X z X‖ ≤ K*(‖z‖+‖H‖)*‖z‖ := by
  obtain ⟨ρ,K,hρ,hK,ha⟩ := expansion_uniform (E:=E) (M:=M) hB
  refine ⟨ρ,K,hρ,hK,?_⟩
  intro x X hX
  obtain ⟨D,_,hD⟩ := ha x X hX
  intro z H hz hH P hP S hS h₀ Z hZ
  let G := fun a => maximalGeodesic I₀ M (maximalGeodesic I₀ M x X a) (P a z)
  let Y := fun s => acceleration LC (fun a => G a s) 0
  obtain ⟨hy,hc⟩ := initial_acceleration X z hP
  have he (s : ℝ) : (fun a => G a s) = Accel.endpoint x X P (s • z) 0 := by
    funext a
    unfold G Accel.endpoint
    rw [smul_zero,add_zero,map_smul,riemannianExp_smul]
  have hb (s : ℝ) : G 0 s = maximalGeodesic I₀ M x (s • z) 1 :=
    (congrFun (he s) 0).trans (Accel.endpoint_smooth x hP (s • z) 0).2
  have hid : alongCurve LC (G 0) Y 0 = D z := by
    apply derivative_of_radial_remainder z (D z) (G 0) Y hb hy (K:=K)
    obtain ⟨r,hr,hn,_⟩ := exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
    have hs : ∀ᶠ s : ℝ in 𝓝 0, ‖s • z‖ < min r ρ :=
      ((continuousAt_id.smul continuousAt_const).norm).eventually
        (gt_mem_nhds (by simpa using lt_min hr hρ : ‖(0:ℝ) • z‖ < min r ρ))
    filter_upwards [hs] with s hs'
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs'
    obtain ⟨T,hT,hT₀⟩ := radial_transport hn (s • z) h₁
    obtain ⟨A,hA⟩ := (hT 1 (right_mem_Icc.mpr zero_le_one)).1
    let V := A.symm (Y s)
    have hv : T 1 V = Y s := by rw [hA]; exact A.apply_symm_apply _
    have heq : T 1 V = acceleration LC (Accel.endpoint x X P (s • z) 0) 0 := by
      rw [hv,← he s]
    obtain ⟨hV,hrest⟩ := hD (s • z) 0 h₂.le (by simpa using hB.le) P hP T hT hT₀ V heq
    refine ⟨T,V,hT,hT₀,hv,hV,?_⟩
    rw [map_smul,norm_zero,add_zero,mul_assoc,← sq] at hrest
    exact hrest
  have heq : D z = -(LC).curvatureTensor x X z X := hid.symm.trans hc
  have h := hD z H hz hH P hP S hS h₀ Z hZ
  rw [heq,sub_neg_eq_add] at h
  exact h

end MAKH.AB.Section51
