module

public import MAKH.GeoPathFirst
public import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Smoothness

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}


variable (hn : ∀ x : M, IsNormalDomain I M x (ball 0 r))
  {a b : ℝ → M} {s : ℝ}

include hn

/-- The derivative of the boundary expression is the full index integral
for endpoints with zero acceleration at the reference parameter. -/
theorem boundary_derivative (ha : ContMDiffAt 𝓘(ℝ) I ∞ a s)
    (hb : ContMDiffAt 𝓘(ℝ) I ∞ b s) (hxy : dist (a s) (b s) < r)
    (ha0 : acceleration (leviCivitaConnection I M) a s = 0)
    (hb0 : acceleration (leviCivitaConnection I M) b s = 0) :
    let F := fun q ↦ segment I r (a q) (b q)
    let V := fun t ↦ curveVelocity I (fun q ↦ F q t) s
    HasDerivAt (fun q ↦ pairing I F q 1 - pairing I F q 0)
      (indexForm I (F s) V V 0 1) s := by
  intro F V
  have hj := variation_jacobi hn ha hb hxy
  have hsub := short_interval hn hxy
  have hsub' : uIcc (0:ℝ) 1 ⊆ geodesicInterval I M (a s)
      (riemannianLog I M (a s) (ball 0 r) (b s)) := by
    rwa [uIcc_of_le zero_le_one]
  have ht₀ := hsub (left_mem_Icc.mpr zero_le_one)
  have ht₁ := hsub (right_mem_Icc.mpr zero_le_one)
  have hd := (ha.continuousAt.dist hb.continuousAt).eventually (gt_mem_nhds hxy)
  have hx : (fun q ↦ F q 0) =ᶠ[𝓝 s] a := hd.mono fun _ hq ↦ (starts_ends hn hq).1
  have hy : (fun q ↦ F q 1) =ᶠ[𝓝 s] b := hd.mono fun _ hq ↦ (starts_ends hn hq).2
  have h₀ := derivative_pairing (F:=F) (s:=s) (t:=0) (variation_smooth hn ha hb hxy ht₀)
    ((hx.acceleration_eq _).trans ha0)
  have h₁ := derivative_pairing (F:=F) (s:=s) (t:=1) (variation_smooth hn ha hb hxy ht₁)
    ((hy.acceleration_eq _).trans hb0)
  have heq := hj.indexForm_eq_inner_sub_inner (W:=V)
    ((hj.contMDiffOn.of_le (by norm_num)).mono hsub') hsub'
  rw [alongCurveWithin_of_mem_nhds _ _ _ (isOpen_geodesicInterval.mem_nhds ht₁),
      alongCurveWithin_of_mem_nhds _ _ _ (isOpen_geodesicInterval.mem_nhds ht₀)] at heq
  change HasDerivAt _ (indexForm I (segment I r (a s) (b s)) _ _ 0 1) s
  rw [heq]
  exact h₁.sub h₀

/-- Second variation of half the squared distance, both endpoints moving. -/
theorem second_sq (ha : ∀ᶠ q in 𝓝 s, ContMDiffAt 𝓘(ℝ) I ∞ a q)
    (hb : ∀ᶠ q in 𝓝 s, ContMDiffAt 𝓘(ℝ) I ∞ b q) (hxy : dist (a s) (b s) < r)
    (ha0 : acceleration (leviCivitaConnection I M) a s = 0)
    (hb0 : acceleration (leviCivitaConnection I M) b s = 0) :
    let F := fun q ↦ segment I r (a q) (b q)
    let V := fun t ↦ curveVelocity I (fun q ↦ F q t) s
    HasDerivAt (deriv (fun q ↦ dist (a q) (b q) ^ 2 / 2))
      (indexForm I (F s) V V 0 1) s := by
  intro F V
  have ha' := ha.self_of_nhds
  have hb' := hb.self_of_nhds
  apply (boundary_derivative hn ha' hb' hxy ha0 hb0).congr_of_eventuallyEq
  filter_upwards [ha, hb, (ha'.continuousAt.dist hb'.continuousAt).eventually
    (gt_mem_nhds hxy)] with q haq hbq hq
  exact (first_sq hn haq hbq hq).deriv


/-- The Hessian of the distance along two endpoint curves with zero
acceleration. Its correction term subtracts the square of the first variation. -/
theorem second (ha : ∀ᶠ q in 𝓝 s, ContMDiffAt 𝓘(ℝ) I ∞ a q)
    (hb : ∀ᶠ q in 𝓝 s, ContMDiffAt 𝓘(ℝ) I ∞ b q) (hxy : dist (a s) (b s) < r)
    (hne : a s ≠ b s)
    (ha0 : acceleration (leviCivitaConnection I M) a s = 0)
    (hb0 : acceleration (leviCivitaConnection I M) b s = 0) :
    let F := fun q ↦ segment I r (a q) (b q)
    let V := fun t ↦ curveVelocity I (fun q ↦ F q t) s
    let d := fun q ↦ dist (a q) (b q)
    HasDerivAt (deriv d) ((indexForm I (F s) V V 0 1 - deriv d s ^ 2) / d s) s := by
  intro F V d
  have ha' := ha.self_of_nhds
  have hb' := hb.self_of_nhds
  have hpos : 0 < d s := dist_pos.mpr hne
  have hc : ContinuousAt d s := ha'.continuousAt.dist hb'.continuousAt
  have hd := first hn ha' hb' hxy hne
  have hd' := (boundary_derivative hn ha' hb' hxy ha0 hb0).fun_div hd hpos.ne'
  have heq : deriv d =ᶠ[𝓝 s] fun q ↦
      (pairing I F q 1 - pairing I F q 0) / d q := by
    filter_upwards [ha, hb, hc.eventually (gt_mem_nhds hxy),
      hc.eventually (lt_mem_nhds hpos)] with q haq hbq hq hp
    exact (first hn haq hbq hq (dist_pos.mp hp)).deriv
  rw [heq.self_of_nhds]
  have hs : ∀ A B : ℝ, (A - (B / d s) ^ 2) / d s =
      (A * d s - B * (B / d s)) / d s ^ 2 := by
    intro A B
    field_simp
  rw [hs]
  exact hd'.congr_of_eventuallyEq heq


/-- A complete intrinsic two-endpoint family for arbitrary tangent data,
including the two derivatives of the Riemannian distance. -/
theorem moving_endpoints {x y : M} (hxy : dist x y < r) (hne : x ≠ y)
    (X : TangentSpace I x) (Y : TangentSpace I y) :
    let a := maximalGeodesic I M x X
    let b := maximalGeodesic I M y Y
    let F := fun q ↦ segment I r (a q) (b q)
    let V := fun t ↦ curveVelocity I (fun q ↦ F q t) 0
    let d := fun q ↦ dist (a q) (b q)
    (∀ᶠ q in 𝓝 (0:ℝ), F q 0 = a q ∧ F q 1 = b q ∧
      pathELength I (F q) 0 1 = edist (a q) (b q)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞
      (fun z : ℝ × ℝ ↦ F z.1 z.2) (0,t)) ∧
    (∃ S : Set ℝ, IsOpen S ∧ Icc (0:ℝ) 1 ⊆ S ∧ IsJacobiFieldOn I (F 0) V S) ∧
    HasDerivAt d ((pairing I F 0 1 - pairing I F 0 0) / dist x y) 0 ∧
    HasDerivAt (deriv d) ((indexForm I (F 0) V V 0 1 - deriv d 0 ^ 2) / dist x y) 0 := by
  intro a b F V d
  have cs (z : M) (Z : TangentSpace I z) :
      ∀ᶠ q in 𝓝 (0:ℝ), ContMDiffAt 𝓘(ℝ) I ∞ (maximalGeodesic I M z Z) q := by
    filter_upwards [(isOpen_geodesicInterval (I:=I) (M:=M) (p:=z) (v:=Z)).mem_nhds
      zero_mem_geodesicInterval] with q hq
    exact (isGeodesicCurveOnFrom_maximalGeodesic z Z).isGeodesicCurveOn.contMDiffAt_infty
      (isOpen_geodesicInterval.mem_nhds hq)
  have ha : ContMDiffAt 𝓘(ℝ) I ∞ a 0 := (cs x X).self_of_nhds
  have hb : ContMDiffAt 𝓘(ℝ) I ∞ b 0 := (cs y Y).self_of_nhds
  have h : dist (a 0) (b 0) = dist x y := by simp [a,b]
  have h' : dist (a 0) (b 0) < r := h.trans_lt hxy
  have n' : a 0 ≠ b 0 := by simpa [a,b] using hne
  refine ⟨?_, fun _ ht ↦ variation_smooth hn ha hb h' (short_interval hn h' ht),
    ⟨_, isOpen_geodesicInterval, short_interval hn h', variation_jacobi hn ha hb h'⟩, ?_, ?_⟩
  · filter_upwards [(ha.continuousAt.dist hb.continuousAt).eventually
      (gt_mem_nhds h')] with q hq
    exact ⟨(starts_ends hn hq).1, (starts_ends hn hq).2, segment_minimizes hn hq⟩
  · rw [← h]
    exact first hn ha hb h' n'
  · rw [← h]
    exact second hn (cs x X) (cs y Y) h' n'
      (acceleration_maximalGeodesic_eq_zero zero_mem_geodesicInterval)
      (acceleration_maximalGeodesic_eq_zero zero_mem_geodesicInterval)

end MAKH.GeoPath
