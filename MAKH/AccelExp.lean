module
public import MAKH.AccelRead
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

/-- Actual Riemannian exponential in a fixed coordinate patch. -/
def geom (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (p : M) (z : E × E) : M :=
  let x := (extChartAt 𝓘(ℝ,E) p).symm z.1
  riemannianExp 𝓘(ℝ,E) M x ((trivializationAt E (TangentSpace 𝓘(ℝ,E)) p).symmL ℝ x z.2)

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]

theorem geom_smooth (p : M) {z : E × E} (hz : z.1 ∈ (extChartAt I₀ p).target) :
    ContMDiffAt 𝓘(ℝ,E × E) I₀ ∞ (geom E p) z := by
  let e := trivializationAt E (TangentSpace I₀) p
  let a := extChartAt I₀ p
  let w : E × E → M × E := fun y => (a.symm y.1,y.2)
  have hs : ContMDiffAt 𝓘(ℝ,E) I₀ ∞ a.symm z.1 :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (extChartAt_target_mem_nhds' hz)
  have hw : ContMDiffAt 𝓘(ℝ,E × E) ((I₀).prod I₀) ∞ w z :=
    (hs.comp z contDiff_fst.contDiffAt.contMDiffAt).prodMk contDiff_snd.contDiffAt.contMDiffAt
  have hb : w z ∈ e.target := e.mem_target.mpr (by simpa [e,w,a] using a.map_target hz)
  let F := e.toOpenPartialHomeomorph.symm ∘ w
  have hF : ContMDiffAt 𝓘(ℝ,E × E) (I₀).tangent ∞ F z := (e.contMDiffAt_symm hb).comp z hw
  have hexp : ContMDiffAt (I₀).tangent I₀ ∞ (fun z : TangentBundle I₀ M =>
      riemannianExp I₀ M z.1 z.2) (F z) := by
    apply contMDiffOn_riemannianExp_tangentBundle.contMDiffAt
    apply isOpen_setOfPred_mem_expDomain.mem_nhds
    change (F z).2 ∈ expDomain I₀ M (F z).1
    rw [expDomain_eq_univ_of_completeSpace]
    exact mem_univ _
  apply (hexp.comp z hF).congr_of_eventuallyEq
  filter_upwards [hw.continuousAt.eventually (e.open_target.mem_nhds hb)] with y hy
  have ht : a.symm y.1 ∈ e.baseSet := e.mem_target.mp hy
  have he : F y = TotalSpace.mk' E (a.symm y.1) (e.symmL ℝ (a.symm y.1) y.2) := by
    rw [Trivialization.symmL_apply _ ht]; exact (e.mk_symm ht y.2).symm
  simp only [Function.comp_apply]
  rw [he]
  rfl

local notation "f(" p ")" => (extChartAt I₀ p ∘ geom E p)

theorem exp_smooth (p : M) {z : E × E} (hz : z.1 ∈ (extChartAt I₀ p).target)
    (hy : geom E p z ∈ (extChartAt I₀ p).source) :
    ContDiffAt ℝ ∞ (f(p)) z :=
  ((contMDiffAt_extChartAt' (by simpa using hy)).comp z (geom_smooth p hz)).contDiffAt

omit [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] in
theorem geom_zero (p : M) (z : E) :
    geom E p (z,0) = (extChartAt I₀ p).symm z := by
  unfold geom;dsimp only;rw [map_zero,riemannianExp_zero]

theorem exp_zero_smooth (p : M) {q : E} (hq : q ∈ (extChartAt I₀ p).target) :
    ContDiffAt ℝ ∞ (f(p)) (q,0) :=
  exp_smooth p hq (by rw [geom_zero]; exact (extChartAt I₀ p).map_target hq)

omit [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] in
theorem geodesic_jet (p : M) {x : M} (hx : x ∈ (extChartAt I₀ p).source)
    (U : TangentSpace I₀ x) :
    let c := extChartAt I₀ p ∘ maximalGeodesic I₀ M x U
    let X := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ x U
    deriv c 0 = X ∧ deriv (deriv c) 0 = -coeff E p (extChartAt I₀ p x) X X := by
  intro c X
  let γ := maximalGeodesic I₀ M x U
  have hp : γ 0 ∈ (extChartAt I₀ p).source := by simpa [γ,maximalGeodesic_zero] using hx
  have hγ := geodesic_smooth U
  have h := (base_coord_deriv p hp (hγ.mdifferentiableAt (by simp))).deriv
  have ht {y : M} (B : TangentSpace I₀ y) (hy : y=x) (hb : B=U) :
      (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ y B = X := by
    subst y;rw [hb]
  have hv : deriv c 0 = X := h.trans (ht _ (maximalGeodesic_zero _ _)
    (curveVelocity_maximalGeodesic_zero _ _))
  have ha := read_acceleration p hγ hp
  dsimp only at ha
  rw [acceleration_maximalGeodesic_eq_zero zero_mem_geodesicInterval,map_zero] at ha
  change 0 = deriv (deriv c) 0 + coeff E p (c 0) (deriv c 0) (deriv c 0) at ha
  rw [hv,show c 0 = extChartAt I₀ p x by simp [c,maximalGeodesic_zero]] at ha
  exact ⟨hv,eq_neg_of_add_eq_zero_left ha.symm⟩

theorem fiber_jet (p : M) {q : E} (hq : q ∈ (extChartAt I₀ p).target) (H : E) :
    fderiv ℝ (f(p)) (q,0) (0,H) = H ∧
    fderiv ℝ (fderiv ℝ (f(p))) (q,0) (0,H) (0,H) = -coeff E p q H H := by
  let c := fun t : ℝ => (q,t • H)
  have hc (t : ℝ) : HasDerivAt c (0,H) t := by
    simpa [c] using (hasDerivAt_const t q).prodMk ((hasDerivAt_id' t).smul_const H)
  have hd : deriv c = fun _ => (0,H) := funext fun t => (hc t).deriv
  have hdd : HasDerivAt (deriv c) 0 0 := by rw [hd]; exact hasDerivAt_const _ _
  have he : c 0 = (q,0) := by simp [c]
  have hf := exp_zero_smooth p hq
  rw [← he] at hf
  have h1 := ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hc 0)).deriv
  have h2 := (second_chain hf (Eventually.of_forall fun t => (hc t).differentiableAt) (hc 0) hdd).deriv
  let e := trivializationAt E (TangentSpace I₀) p
  let a := extChartAt I₀ p
  let x := a.symm q
  let U := e.symmL ℝ x H
  have hx : x ∈ a.source := a.map_target hq
  have ht : x ∈ e.baseSet := by simpa [e,a] using hx
  have hc' : f(p) ∘ c = a ∘ maximalGeodesic I₀ M x U := by
    funext t
    simp only [Function.comp_apply,c,geom,map_smul,riemannianExp_smul]
    rfl
  rw [he,hc'] at h1 h2
  rw [map_zero,add_zero] at h2
  have h := geodesic_jet p hx U
  dsimp only at h
  have hu : e.continuousLinearMapAt ℝ x U = H := e.continuousLinearMapAt_symmL ht H
  rw [hu,show extChartAt I₀ p x = q from a.right_inv hq] at h
  exact ⟨h1.symm.trans h.1,h2.symm.trans h.2⟩

theorem exp_derivative (p : M) {q : E} (hq : q ∈ (extChartAt I₀ p).target) (X H : E) :
    fderiv ℝ (f(p)) (q,0) (X,H) = X+H := by
  let c := fun t : ℝ => (q+t • X,(0:E))
  have hc : HasDerivAt c (X,0) 0 := by
    simpa [c] using (((hasDerivAt_id' (0:ℝ)).smul_const X).const_add q).prodMk
      (hasDerivAt_const (0:ℝ) (0:E))
  have he : c 0 = (q,0) := by simp [c]
  have hf := exp_zero_smooth p hq
  rw [← he] at hf
  have h1 := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hc
  have heq : f(p) ∘ c =ᶠ[𝓝 0] fun t : ℝ => q+t • X := by
    have ht : Tendsto (fun t : ℝ => q+t • X) (𝓝 0) (𝓝 q) :=
      by simpa [c] using hc.continuousAt.fst.tendsto
    filter_upwards [ht.eventually (extChartAt_target_mem_nhds' hq)] with t ht'
    simp only [Function.comp_apply,c,geom_zero,(extChartAt I₀ p).right_inv ht']
  have hh : HasDerivAt (fun t : ℝ => q+t • X) X 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const X).const_add q
  have hbase := h1.unique (hh.congr_of_eventuallyEq heq)
  rw [he] at hbase
  rw [show (X,H) = (X,0)+(0,H) by simp,map_add,hbase,(fiber_jet p hq H).1]

theorem acceleration_zero (p : M) {q : E} (hq : q ∈ (extChartAt I₀ p).target) (X H : E) :
    form (f(p)) (coeff E p) ((q,0),X,H) = 0 := by
  apply form_zero (exp_zero_smooth p hq) _ _ (fun h => (fiber_jet p hq h).2)
    (coeff_comm p hq)
  · simp only [Function.comp_apply,geom_zero,(extChartAt I₀ p).right_inv hq]
  · filter_upwards [extChartAt_target_mem_nhds' hq] with y hy
    exact exp_derivative p hy

end MAKH.Accel
