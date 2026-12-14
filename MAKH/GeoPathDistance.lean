module

public import MAKH.GeoPathIndex

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

theorem transport_change_target {x y z : M} (he : y = z)
    (U : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y) :
    ∃ W : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I z, ∀ Z, U Z = W Z := by
  subst z
  exact ⟨U,fun _ ↦ rfl⟩

end

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}


theorem distance_smooth (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {a b : ℝ → M} {s : ℝ} (ha : ContMDiffAt 𝓘(ℝ) I ∞ a s)
    (hb : ContMDiffAt 𝓘(ℝ) I ∞ b s) (hxy : dist (a s) (b s) < r)
    (hne : a s ≠ b s) :
    ContDiffAt ℝ ∞ (fun t ↦ dist (a t) (b t)) s := by
  let V : ∀ t, TangentSpace I (a t) :=
    fun t ↦ riemannianLog I M (a t) (ball 0 r) (b t)
  have hV : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (a t) (V t)) s :=
    (lift_smooth hn hxy).comp s (ha.prodMk hb)
  have h : ContDiffAt ℝ ∞ (fun t ↦ ‖V t‖ ^ 2) s := by
    have hm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t ↦ inner ℝ (V t) (V t)) s :=
      ContMDiffAt.inner_bundle (v:=V) (w:=V) hV hV
    simpa only [real_inner_self_eq_norm_sq] using contMDiffAt_iff_contDiffAt.mp hm
  have hp : ‖V s‖ ≠ 0 := (log_dist hn hxy).trans_ne (dist_pos.mpr hne).ne'
  apply (h.sqrt (pow_ne_zero 2 hp)).congr_of_eventuallyEq
  filter_upwards [(ha.continuousAt.dist hb.continuousAt).eventually
    (gt_mem_nhds hxy)] with t ht
  rw [Real.sqrt_sq (norm_nonneg _)]
  exact (log_dist hn ht).symm

omit [IsRiemannianManifold I M] in
theorem geodesic_smooth {x : M} (X : TangentSpace I x) :
    ContMDiffAt 𝓘(ℝ) I ∞ (maximalGeodesic I M x X) 0 :=
  (isGeodesicCurveOnFrom_maximalGeodesic x X).isGeodesicCurveOn.contMDiffAt_infty
    (isOpen_geodesicInterval.mem_nhds zero_mem_geodesicInterval)

/-- The parallel isometry and the unit radial vector at the first endpoint.
Their construction depends only on the pair, before specifying the variations. -/
theorem parallel_data (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {x y : M} (hxy : dist x y < r) (hne : x ≠ y) :
    ∃ (U : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y) (e : TangentSpace I x),
      ‖e‖ = 1 ∧
      ∃ P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (segment I r x y t),
        Transport (x:=x) (I:=I) (segment I r x y) P ∧
        (∀ Z, P 0 Z = Z) ∧ (∀ Z, P 1 Z = U Z) ∧
        ∀ t ∈ Icc (0:ℝ) 1, P t (dist x y • e) = curveVelocity I (segment I r x y) t := by
  obtain ⟨P,hP,h0,hvel⟩ := segment_transport hn hxy
  obtain ⟨U,hU⟩ := (hP 1 (right_mem_Icc.mpr zero_le_one)).1
  obtain ⟨W,hW⟩ := transport_change_target (I:=I) (x:=x) (starts_ends hn hxy).2 U
  have hd := dist_pos.mpr hne
  refine ⟨W,(dist x y)⁻¹ • riemannianLog I M x (ball 0 r) y, ?_, P,hP,h0,
    fun Z ↦ (hU Z).trans (hW Z), ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd), log_dist hn hxy,
      inv_mul_cancel₀ hd.ne']
  · rw [smul_inv_smul₀ hd.ne']
    exact hvel


theorem jacobi_endpoints (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {K : ℝ} (hc : CurvatureBound I M K) (hK : 0 ≤ K)
    {x y : M} (hxy : dist x y < r) (hne : x ≠ y) (hs : K*(dist x y)^2 ≤ 1/2)
    {U : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y} {e : TangentSpace I x}
    {P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (segment I r x y t)}
    (hP : Transport (x:=x) (I:=I) (segment I r x y) P)
    (h0 : ∀ Z, P 0 Z = Z) (h1 : ∀ Z, P 1 Z = U Z)
    (hvel : ∀ t ∈ Icc (0:ℝ) 1, P t (dist x y • e) = curveVelocity I (segment I r x y) t)
    (X Y : TangentSpace I x) {γ : ℝ → M} (hγ : γ = segment I r x y)
    {V : ∀ t, TangentSpace I (γ t)} (hX : V 0 = X) (hY : V 1 = U Y)
    {S : Set ℝ} (hS : IsOpen S) (hsub : Icc (0:ℝ) 1 ⊆ S) (hj : IsJacobiFieldOn I γ V S) :
    (inner ℝ (V 1) (curveVelocity I γ 1) - inner ℝ (V 0) (curveVelocity I γ 0)) / dist x y =
      inner ℝ e Y - inner ℝ e X ∧
    indexForm I γ V V 0 1 ≤ ‖Y-X‖^2 + 4*K*(dist x y)^2*(‖X‖^2 + ‖Y‖^2) := by
  subst γ
  have ht₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have ht₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hX' : V 0 = P 0 X := hX.trans (h0 X).symm
  have hY' : V 1 = P 1 Y := hY.trans (h1 Y).symm
  refine ⟨?_,index_bound hP hS hsub hj hc hK hs (fun _ ht ↦ segment_speed hn hxy ht) hX' hY'⟩
  rw [hX', hY', ← hvel 0 ht₀, ← hvel 1 ht₁, hP.inner ht₁, hP.inner ht₀,
    real_inner_comm (dist x y • e) Y, real_inner_comm (dist x y • e) X,
    real_inner_smul_left, real_inner_smul_left, ← mul_sub, mul_div_cancel_left₀ _
      (dist_pos.mpr hne).ne']

/-- The sharp Euclidean leading term and a uniform quadratic error in the
index estimate give the distance Hessian along genuine endpoint geodesics. -/
theorem distance_estimate (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
    {K : ℝ} (hc : CurvatureBound I M K) (hK : 0 ≤ K)
    {x y : M} (hxy : dist x y < r) (hne : x ≠ y) (hs : K*(dist x y)^2 ≤ 1/2)
    {U : TangentSpace I x ≃ₗᵢ[ℝ] TangentSpace I y} {e : TangentSpace I x}
    {P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (segment I r x y t)}
    (hP : Transport (x:=x) (I:=I) (segment I r x y) P)
    (h0 : ∀ Z, P 0 Z = Z) (h1 : ∀ Z, P 1 Z = U Z)
    (hvel : ∀ t ∈ Icc (0:ℝ) 1, P t (dist x y • e) = curveVelocity I (segment I r x y) t)
    (X Y : TangentSpace I x) :
    let a := maximalGeodesic I M x X
    let b := maximalGeodesic I M y (U Y)
    let d := fun q ↦ dist (a q) (b q)
    let δ := inner ℝ e Y - inner ℝ e X
    ContDiffAt ℝ ∞ d 0 ∧ deriv d 0 = δ ∧
      deriv (deriv d) 0 ≤ (‖Y-X‖^2 - δ^2) / dist x y +
        4*K*(‖X‖^2 + ‖Y‖^2)*dist x y := by
  intro a b d δ
  let F := fun q ↦ segment I r (a q) (b q)
  let V := fun t ↦ curveVelocity I (fun q ↦ F q t) 0
  have hd : dist (a 0) (b 0) = dist x y := by simp [a,b]
  have hne' : a 0 ≠ b 0 := by simpa [a,b] using hne
  obtain ⟨he, _, ⟨S,hS,hsub,hj⟩, hfst, hsnd⟩ := moving_endpoints hn hxy hne X (U Y)
  have hx : (fun q ↦ F q 0) =ᶠ[𝓝 0] a := he.mono (fun _ h ↦ h.1)
  have hy : (fun q ↦ F q 1) =ᶠ[𝓝 0] b := he.mono (fun _ h ↦ h.2.1)
  have hv₀ : V 0 = X := (hx.curveVelocity_eq (I:=I)).trans (curveVelocity_maximalGeodesic_zero x X)
  have hv₁ : V 1 = U Y := (hy.curveVelocity_eq (I:=I)).trans
    (curveVelocity_maximalGeodesic_zero y (U Y))
  have hcentral : F 0 = segment I r x y := by simp [F,a,b]
  obtain ⟨hf,hg⟩ := jacobi_endpoints hn hc hK hxy hne hs hP h0 h1 hvel X Y
    hcentral (V:=V) hv₀ hv₁ hS hsub hj
  have hδ : deriv d 0 = δ := hfst.deriv.trans hf
  refine ⟨distance_smooth hn (geodesic_smooth X) (geodesic_smooth (U Y))
    (hd.trans_lt hxy) hne', hδ,?_⟩
  have hder : deriv (deriv d) 0 = (indexForm I (F 0) V V 0 1 - deriv d 0 ^ 2) /
      dist x y := hsnd.deriv
  have hp := dist_pos.mpr hne
  rw [hder,hδ]
  apply (div_le_iff₀ hp).mpr
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  linarith only [hg]

end MAKH.GeoPath
