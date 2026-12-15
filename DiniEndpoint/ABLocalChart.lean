module

public import DiniEndpoint.ABSharpTrace

/-! Smooth concentric chart cutoffs on an arbitrary manifold. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {o : M} {R : ℝ} {Q : ℕ → E → ℝ} {u : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

def Fits (E : Type*) [NormedAddCommGroup E] [ChartedSpace E M] (o : M) (R : ℝ) : Prop :=
  closedBall (chartAt E o o) R ⊆ (chartAt E o).target

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem exists_fits (o : M) {r : ℝ} (hr : 0 < r) :
    ∃ R ∈ Ioc 0 r, Fits E o R := by
  obtain ⟨s,hs,hs'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((chartAt E o).open_target.mem_nhds ((chartAt E o).map_source (mem_chart_source E o)))
  exact ⟨min r s,⟨lt_min hr hs,min_le_left _ _⟩,(closedBall_subset_closedBall
    (min_le_right _ _)).trans hs'⟩

def unitBump (E : Type*) [NormedAddCommGroup E] : ContDiffBump (0:E) :=
  ⟨1/2,3/4,by norm_num,by norm_num⟩

def bumpTerm (R : ℝ) (Q : ℕ → E → ℝ) (i : ℕ) (x : E) : ℝ :=
  unitBump E ((radius R i)⁻¹ • x) * (Q (i+1) x - Q i x)

/-- In the chosen coordinates Q is a sequence of homogeneous quadratics. -/
def correction (o : M) (R : ℝ) (Q : ℕ → E → ℝ) (i : ℕ) (p : M) : ℝ := by
  classical
  exact if p ∈ (chartAt E o).source then
    bumpTerm R Q i (chartAt E o p - chartAt E o o) else 0

def raw (u : M → ℝ) (o : M) (R : ℝ) (Q : ℕ → E → ℝ) (k : ℕ) (p : M) :=
  u p + ∑ i ∈ Finset.range k, correction o R Q i p

def normalized (u : M → ℝ) (o : M) (R : ℝ) (Q : ℕ → E → ℝ) (k : ℕ) (p : M) :=
  raw u o R Q k p - sSup (range (raw u o R Q k))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem bumpTerm_inner (hR : 0 < R) (Q : ℕ → E → ℝ) (i : ℕ) {x : E}
    (hx : ‖x‖ ≤ radius R i / 2) : bumpTerm R Q i x = Q (i+1) x - Q i x := by
  have hp := radius_pos hR i
  have h : (radius R i)⁻¹ • x ∈ closedBall (0:E) (unitBump E).rIn := by
    rw [mem_closedBall, dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,
      ← div_eq_inv_mul,div_le_iff₀ hp]
    change ‖x‖ ≤ 1/2 * radius R i
    linarith only [hx]
  rw [bumpTerm,(unitBump E).one_of_mem_closedBall h,one_mul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem bumpTerm_far (hR : 0 < R) (Q : ℕ → E → ℝ) (i : ℕ) {x : E}
    (hx : 3/4 * radius R i ≤ ‖x‖) : bumpTerm R Q i x = 0 := by
  have hp := radius_pos hR i
  have h : (unitBump E).rOut ≤ dist ((radius R i)⁻¹ • x) 0 := by
    rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,
      ← div_eq_inv_mul,le_div_iff₀ hp]
    exact hx
  rw [bumpTerm,(unitBump E).zero_of_le_dist h,zero_mul]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem bumpTerm_outer (hR : 0 < R) (Q : ℕ → E → ℝ) (i : ℕ) {x : E}
    (hx : radius R i ≤ ‖x‖) : bumpTerm R Q i x = 0 :=
  bumpTerm_far hR Q i (by linarith only [hx,radius_pos hR i])

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem correction_coord (hf : Fits E o R) (Q : ℕ → E → ℝ) (i : ℕ)
    {z : E} (hz : z ∈ closedBall (chartAt E o o) R) :
    correction o R Q i ((chartAt E o).symm z) = bumpTerm R Q i (z - chartAt E o o) := by
  rw [correction,ite_eq_left ((chartAt E o).map_target (hf hz)),(chartAt E o).right_inv (hf hz)]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem correction_support (hR : 0 < R) (Q : ℕ → E → ℝ) (i : ℕ) (p : M)
    (hp : p ∉ (chartAt E o).symm '' closedBall (chartAt E o o) (radius R i)) :
    correction o R Q i p = 0 := by
  by_cases hm : p ∈ (chartAt E o).source
  · rw [correction,ite_eq_left hm]
    apply bumpTerm_outer hR
    by_contra! ht
    exact hp ⟨chartAt E o p,mem_closedBall.mpr (by rw [dist_eq_norm]; exact ht.le),
      (chartAt E o).left_inv hm⟩
  · rw [correction,ite_eq_right hm]

theorem correction_smooth (hR : 0 < R) (hf : Fits E o R)
    (hq : ∀ i, ContDiff ℝ ∞ (Q i)) (i : ℕ) :
    ContMDiff I₀ 𝓘(ℝ) ∞ (correction o R Q i) := by
  intro p
  by_cases hp : p ∈ (chartAt E o).source
  · have hb : ContDiff ℝ ∞ (fun z : E => bumpTerm R Q i (z - chartAt E o o)) := by
      have hc : ContDiff ℝ ∞ (unitBump E : E → ℝ) := (unitBump E).contDiff
      unfold bumpTerm
      exact (hc.comp (contDiff_const.smul (contDiff_id.sub contDiff_const))).mul
        (((hq _).sub (hq _)).comp (contDiff_id.sub contDiff_const))
    apply (hb.comp_contMDiffAt ((contMDiffOn_chart (I:=I₀) (n:=∞) (x:=o)).contMDiffAt
      ((chartAt E o).open_source.mem_nhds hp))).congr_of_eventuallyEq
    filter_upwards [(chartAt E o).open_source.mem_nhds hp] with q hq'
    rw [correction,ite_eq_left hq']
    rfl
  · have hsub := (closedBall_subset_closedBall (x:=chartAt E o o)
        (radius_mem hR i).2).trans hf
    have hc := ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt E o).continuousOn_symm.mono hsub)).isClosed
    have hn : p ∉ (chartAt E o).symm '' closedBall (chartAt E o o) (radius R i) := by
      rintro ⟨x,hx,rfl⟩
      exact hp ((chartAt E o).map_target (hsub hx))
    apply (contMDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hc.isOpen_compl.mem_nhds hn] with q hq'
    exact correction_support hR Q i q hq'

theorem raw_smooth (hR : 0 < R) (hf : Fits E o R) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hq : ∀ i, ContDiff ℝ ∞ (Q i)) (k : ℕ) :
    ContMDiff I₀ 𝓘(ℝ) ∞ (raw u o R Q k) :=
  hu.add (ContMDiff.sum fun i _ => correction_smooth hR hf hq i)

theorem normalized_smooth (hR : 0 < R) (hf : Fits E o R) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hq : ∀ i, ContDiff ℝ ∞ (Q i)) (k : ℕ) :
    ContMDiff I₀ 𝓘(ℝ) ∞ (normalized u o R Q k) :=
  (raw_smooth hR hf hu hq k).sub contMDiff_const

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem increment (u : M → ℝ) (o : M) (R : ℝ) (Q : ℕ → E → ℝ) (k : ℕ) (p q : M) :
    centered (normalized u o R Q (k+1) - normalized u o R Q k) p q =
      correction o R Q k q - correction o R Q k p := by
  simp only [centered, Pi.sub_apply, normalized,raw,Finset.sum_range_succ]
  ring

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem normalized_axis (hR : 0 < R) (hf : Fits E o R) (u : M → ℝ)
    {w : E} (hw : ‖w‖ = 1) {γ : ℝ} {L : ℕ → ℝ}
    (hq : ∀ i (s : ℝ), Q i (s • w) = γ * L i * s^2) :
    AxisCorrections (normalized u o R Q) o (axis o w) R γ L := by
  have hz (i : ℕ) : Q i 0 = 0 := by simpa using hq i 0
  intro i s hs
  have hd : ‖s • w‖ = |s| := by simp [norm_smul,hw]
  have hm : chartAt E o o + s • w ∈ closedBall (chartAt E o o) R := by
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left,hd]
  have hc : correction o R Q i o = 0 := by
    rw [correction,ite_eq_left (mem_chart_source E o),sub_self,bumpTerm,hz,hz,sub_self,mul_zero]
  rw [increment,hc,sub_zero,axis,correction_coord hf _ _ hm,add_sub_cancel_left]
  constructor
  · intro h
    rw [bumpTerm_inner hR _ _ (hd.le.trans h),hq,hq]
    ring
  · intro h
    exact bumpTerm_outer hR _ _ (h.trans hd.ge)

/- All preceding cutoffs are identically one on the next ball. -/
omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw_coord (hR : 0 < R) (hf : Fits E o R) (u : M → ℝ)
    (Q : ℕ → E → ℝ) (k : ℕ) {z : E} (hz : z ∈ closedBall (chartAt E o o) (radius R k)) :
    localPotential E (raw u o R Q k) o z =
      localPotential E u o z + (Q k (z - chartAt E o o) - Q 0 (z - chartAt E o o)) := by
  have hm := closedBall_subset_closedBall (radius_mem hR k).2 hz
  have hnorm : ‖z - chartAt E o o‖ ≤ radius R k := by rwa [mem_closedBall,dist_eq_norm] at hz
  unfold localPotential
  simp only [Function.comp_apply,raw]
  congr 1
  rw [← Finset.sum_range_sub (fun i => Q i (z - chartAt E o o)) k]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [correction_coord hf Q i hm]
  apply bumpTerm_inner hR
  have he : radius R (i+1) = radius R i * (1/4) := by simp [radius,pow_succ,mul_assoc]
  have hle := radius_antitone hR (show i+1 ≤ k from Finset.mem_range.mp hi)
  exact hnorm.trans (hle.trans (by rw [he]; linarith only [radius_pos hR i]))

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem off_center (hR : 0 < R) (Q : ℕ → E → ℝ) (p : M) (hp : p ≠ o) :
    ∃ N : ℕ, ∀ᶠ q in 𝓝 p, ∀ i ≥ N, correction o R Q i q = 0 := by
  obtain ⟨s,t,hs,ht,hs',ht',hd⟩ := t2_separation hp
  have hsym : Tendsto (chartAt E o).symm (𝓝 (chartAt E o o)) (𝓝 o) := by
    simpa [(chartAt E o).left_inv (mem_chart_source E o)] using
      ((chartAt E o).continuousAt_symm ((chartAt E o).map_source (mem_chart_source E o))).tendsto
  obtain ⟨d,hd',hm⟩ := nhds_basis_closedBall.mem_iff.mp (hsym (ht.mem_nhds ht'))
  obtain ⟨N,hN⟩ := ((radius_tends hR).eventually
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r < d from
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd'))).exists
  refine ⟨N,?_⟩
  filter_upwards [hs.mem_nhds hs'] with q hq i hi
  apply correction_support hR
  rintro ⟨x,hx,rfl⟩
  exact disjoint_left.mp hd hq (hm (closedBall_subset_closedBall
    ((radius_antitone hR hi).trans hN.le) hx))

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {v F G : M → ℝ} {b : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem potential_germ (J : EndField E M) (ωg : TwoField E M)
    {p : M} {a : ℝ} (hg : u =ᶠ[𝓝 p] (fun q => v q + a)) :
    potentialForm u (inFrame J) (atCenter ωg) p =
      potentialForm v (inFrame J) (atCenter ωg) p := by
  let z := chartAt E p p
  have ht : Tendsto (chartAt E p).symm (𝓝 z) (𝓝 p) := by
    simpa [z,(chartAt E p).left_inv (mem_chart_source E p)] using
      ((chartAt E p).continuousAt_symm ((chartAt E p).map_source (mem_chart_source E p))).tendsto
  have he : localPotential E u p =ᶠ[𝓝 z] fun y => localPotential E v p y + a :=
    ht.eventually hg
  have hd : dc (inFrame J p) (localPotential E u p) =ᶠ[𝓝 z]
      dc (inFrame J p) (localPotential E v p) := by
    filter_upwards [he.fderiv (𝕜:=ℝ)] with y hy
    rw [dc,dc,hy,fderiv_add_const]
  ext X Y
  rw [potentialForm_apply,potentialForm_apply]
  unfold z at hd
  simp only [complexHessian,type11,ddc,hd.fderiv_eq (𝕜:=ℝ)]

theorem datum_germ (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : solution n hw hχ u F b) (hv : solution n hw hχ v G b)
    {p : M} {a : ℝ} (hg : u =ᶠ[𝓝 p] (fun q => v q + a)) : F p = G p := by
  have hj := frame_square hJ p (mem_extChartAt_target p)
  have hvol := volume_ratio _ hj hd _ _
    (potentialForm_skew v (inFrame J) _ p (center_skew hw p))
    (potentialForm_type v _ _ p hj (center_type hw p)) (hv.2.2.1 p)
    (center_skew hχ p) (center_type hχ p) (center_positive hχ p)
  have hf := hu.2.2.2 p
  have he := potential_germ J ωg hg
  have hf' : realWedge (potentialForm v (inFrame J) (atCenter ωg) p)
      (potentialForm_skew v _ _ p (center_skew hw p)) ^ n =
     Real.exp (F p + b) • realWedge (atCenter χ p) (center_skew hχ p) ^ n := by
    convert hf using 3
    exact he.symm
  exact add_right_cancel (hvol.unique hf' (hv.2.2.2 p))

theorem normalized_localized (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hR : 0 < R) {A : ℕ → M → ℝ}
    (hs : ∀ k, solution n hw hχ (normalized u o R Q k) (A k) b) :
    Localized (normalized u o R Q) A o := by
  intro p hp
  obtain ⟨N,hN⟩ := off_center hR Q p hp
  refine ⟨N,?_⟩
  filter_upwards [hN,hN.eventually_nhds] with q hq hq' i hi
  constructor
  · rw [increment,hq i hi,hN.self_of_nhds i hi,sub_self]
  · apply datum_germ hd hJ (hs (i+1)) (hs i) (a:=normalized u o R Q (i+1) p - normalized u o R Q i p)
    filter_upwards [hq'] with z hz
    have e := increment u o R Q i p z
    rw [hz i hi,hN.self_of_nhds i hi] at e
    simp only [centered, Pi.sub_apply] at e
    linarith only [e]

end MAKH.ABSharp
