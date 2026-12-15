module

public import DiniEndpoint.ABTheorems

/-! C¹ convergence for the very same normalized cutoffs as in §8.4.
The bound on the Lipschitz constants is summable even with the coarse
majorant (1+i) R 4⁻ⁱ.  No equicontinuity of the Hessians is used. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Mollify MAKH.Frozen MAKH.AB

set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- Uniform convergence of functions on M and of their first derivatives
on a neighbourhood of each chart centre. On compact M a finite subcover
suffices. The limit and its derivatives are identified, including at o. -/
def ConvergesC1 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type*} [MetricSpace X] [ChartedSpace E X] (U : ℕ → X → ℝ) : Prop :=
  ∃ u, TendstoUniformly U u atTop ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 1 u ∧
    ∀ x : X, ∃ W : Set E, IsOpen W ∧ chartAt E x x ∈ W ∧ W ⊆ (chartAt E x).target ∧
      TendstoUniformlyOn (fun i ↦ fderiv ℝ (localPotential E (U i) x))
        (fderiv ℝ (localPotential E u x)) atTop W

omit [FiniteDimensional ℝ E] in
theorem convergesC1_of_increments (hc : ChartDistance E M) {U : ℕ → M → ℝ}
    {R H C : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hs : ∀ i, ContMDiff I₀ 𝓘(ℝ) ∞ (U i))
    (hb : ∀ i x, |U (i+1) x - U i x| ≤ H * radius R i)
    (hl : ∀ i x y, |(U (i+1) x - U i x) - (U (i+1) y - U i y)| ≤
      C * ((1+(i:ℝ)) * radius R i) * dist x y) :
    ConvergesC1 E U := by
  have hr : Summable (radius R) := (summable_geometric_of_lt_one (by norm_num :
    (0:ℝ) ≤ 1/4) (by norm_num)).mul_left R
  obtain ⟨u,hu⟩ := uniform_of_summable_increments (hr.mul_left H) hb
  have hw : Summable (fun i : ℕ => (1+(i:ℝ))*radius R i) := by
    have ha := weight_summable (Ω:=fun _ => 1) (ε:=1) hR
      (fun _ => ⟨by norm_num,by norm_num⟩)
    simpa only [show weight (fun _ => 1) R 1 =
        (fun i : ℕ => (1+(i:ℝ))*radius R i) from by funext i; simp [weight,mass,mul_comm]]
      using ha
  have loc (x : M) : ∃ W : Set E, IsOpen W ∧ chartAt E x x ∈ W ∧ W ⊆ (chartAt E x).target ∧
      ContDiffOn ℝ 1 (localPotential E u x) W ∧
      TendstoUniformlyOn (fun i ↦ fderiv ℝ (localPotential E (U i) x))
        (fderiv ℝ (localPotential E u x)) atTop W := by
    obtain ⟨K,hK,_,V,hV,hmap⟩ := hc x
    obtain ⟨W,hwv,ho,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hV
      ((chartAt E x).open_target.mem_nhds ((chartAt E x).map_source (mem_chart_source E x))))
    have hwt : W ⊆ (chartAt E x).target := fun _ h => (hwv h).2
    let f (i : ℕ) := localPotential E (U i) x
    let g (i : ℕ) := fderiv ℝ (f i)
    let d (i : ℕ) (y : E) := g (i+1) y - g i y
    have hf (i : ℕ) (y : E) (hy : y ∈ W) : ContDiffAt ℝ 2 (f i) y :=
      ho.contDiffOn_iff.mp (potential_smoothOn ((hs i).of_le (by simp)) x hwt) hy
    have hfd (i : ℕ) (y : E) (hy : y ∈ W) := (hf i y hy).differentiableAt (by simp)
    have hd (i : ℕ) (y : E) (hy : y ∈ W) :
        ‖d i y‖ ≤ C * ((1+(i:ℝ))*radius R i) * K := by
      have hri := radius_pos hR i
      have hk : 0 < K := zero_lt_one.trans_le hK
      unfold d g
      rw [← fderiv_sub (hfd (i+1) y hy) (hfd i y hy)]
      apply norm_fderiv_le_of_lip' ℝ (by positivity)
      filter_upwards [ho.mem_nhds hy] with z hz
      rw [Real.norm_eq_abs, mul_assoc (C * _) K, ← dist_eq_norm]
      exact (hl i ((chartAt E x).symm z) ((chartAt E x).symm y)).trans
        (mul_le_mul_of_nonneg_left (hmap z (hwv hz).1 y (hwv hy).1) (by positivity))
    have ht := tendstoUniformlyOn_tsum_nat (f:=d) ((hw.mul_left C).mul_right K) hd
    have hc₀ : TendstoUniformlyOn (fun _ : ℕ => g 0) (g 0) atTop W :=
      Metric.tendstoUniformlyOn_iff.mpr fun _ hε => Eventually.of_forall fun _ _ _ =>
        (dist_self _).trans_lt hε
    have he : (fun N y => ∑ i ∈ Finset.range N, d i y) + (fun _ : ℕ => g 0) = g := by
      funext N y
      change (∑ i ∈ Finset.range N, (g (i+1) y - g i y)) + g 0 y = g N y
      rw [Finset.sum_range_sub (fun i => g i y), sub_add_cancel]
    let L := (fun y => ∑' i, d i y) + g 0
    have hL : TendstoUniformlyOn g L atTop W := he ▸ ht.add hc₀
    have hf₀ (z : E) (_ : z ∈ W) :
        Tendsto (fun i ↦ f i z) atTop (𝓝 (localPotential E u x z)) :=
      hu.tendsto_at ((chartAt E x).symm z)
    have hL' (y : E) (hy : y ∈ W) : HasFDerivAt (localPotential E u x) (L y) y :=
      hasFDerivAt_of_tendstoLocallyUniformlyOn ho hL.tendstoLocallyUniformlyOn
        (fun i z hz ↦ (hfd i z hz).hasFDerivAt) hf₀ hy
    have heq : EqOn (fderiv ℝ (localPotential E u x)) L W := fun y hy => (hL' y hy).fderiv
    have hcont : ContinuousOn L W := by
      apply hL.tendstoLocallyUniformlyOn.continuousOn
      apply Eventually.frequently
      exact Eventually.of_forall fun i y hy =>
        ((hf i y hy).fderiv_right (m:=1) le_rfl).continuousAt.continuousWithinAt
    refine ⟨W,ho,hx,hwt,?_,hL.congr_right heq.symm⟩
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) ho).mpr
      ⟨fun z hz ↦ (hL' z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr (hcont.congr heq)
  refine ⟨u,hu,?_,?_⟩
  · intro x
    obtain ⟨W,ho,hx,_,hd,_⟩ := loc x
    rw [contMDiffAt_iff_source]
    have hr' : Set.range I₀ = Set.univ := by simp
    rw [hr', contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
    exact ho.contDiffOn_iff.mp hd hx
  · intro x
    obtain ⟨W,ho,hx,hwt,_,h⟩ := loc x
    exact ⟨W,ho,hx,hwt,h⟩

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} {i₀ : Fin n}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R ε L K r₀ r C : ℝ} {Ω : ℝ → ℝ} {u : M → ℝ} {b : ℝ}

theorem ChartErrors.cutoffs_with_C1 {d : chartDiagonal J ωg u o i₀} (p : ChartErrors d Ω R ε L)
    (hd : finrank ℝ E = 2*n) (hn : 2 ≤ n) (hJ : IsComplexField J)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hs : solution n hw hχ u 0 b)
    (hL : 1 ≤ L)
    (hlog : DerivativeBounds (logIncrementMap (1 : Matrix (Fin n) (Fin n) ℂ)) r C)
    (hR : R ∈ Ioc 0 r₀) (hε : 0 < ε) (hf : Fits E o R)
    (hv : ∀ z ∈ closedBall (chartAt E o o) R,
      (entries (inFrame J o z) (inFrameForm χ o z) d.v).det ≠ 0)
    (hδ : ∀ i, ε * Ω (radius R i) ∈ Icc 0 1)
    (hβ : ∀ i, L * weight Ω R ε i ≤ min r (1/16))
    (hδ' : ∀ i, L * (ε * Ω (radius R i)) ≤ min r (1/16))
    (hamp : 5*C*L^2 * ε * Ω R * (1 + 16*R/9) ≤ K)
    (hmod : 5*C*L^2 * ε * (2 + 16*R/9) ≤ 1) :
    ∃ Z : Cutoffs n hw hχ K r₀ Ω o, ConvergesC1 E Z.U ∧ ∃ H : ℝ, ∀ i x,
      |Z.U i x| + ‖mfderiv I₀ 𝓘(ℝ) (Z.U i) x‖ ≤ H := by
  let j := inFrame J o (chartAt E o o)
  let B := potentialForm u (inFrame J) (atCenter ωg) o
  let Q := d.model (stretch n Ω R ε) (shrink n Ω R ε)
  let U := normalized u o R Q
  have hm (i : ℕ) := zero_lt_one.trans_le (mass_interval hδ i).1
  have hj : ∀ X, j (j X) = -X := frame_square hJ o (mem_extChartAt_target o)
  have hsk := potentialForm_skew u (inFrame J) _ o (center_skew hw o)
  have ht := potentialForm_type u (inFrame J) _ o hj (center_type hw o)
  have hq : ∀ i, ContDiff ℝ ∞ (Q i) := d.toPlane.smooth _ _
  have ha := p.positive hd hJ hw hR.1 hf hm
    (fun i => (le_min_iff.mp (hβ i)).2) (fun i => (le_min_iff.mp (hδ' i)).2)
  obtain ⟨A,h0,hA,hsA,hloc,_⟩ := normalized_data hd hJ hR.1 hf hu hs hq ha
  let v := p.toScaled hd hJ hR.1 hf hv h0 hA
  have hd' : DerivativeBounds (logIncrementMap (diagonalForm (fun _ : Fin n => 1))) r C := by
    rw [diagonal_one]
    exact hlog
  have hb₁ (i : ℕ) := (le_min_iff.mp (hβ i)).1
  have hd₁ (i : ℕ) := (le_min_iff.mp (hδ' i)).1
  have hC := hlog.bound
  have hc : 0 ≤ ‖B‖ * ‖j‖ / 2 := by positivity
  have hbound := normalized_bound hR.1 hf hu hq hc
    (d.toPlane.size hsk hj ht (hs.2.2.1 o) n hδ)
  have haxis := normalized_axis hR.1 hf u d.unit (d.toPlane.axis_value hsk hj
    (stretch n Ω R ε) (shrink n Ω R ε))
  have hp : d.P d.w ≠ 0 := ((d.toPlane.on_axis hsk hj).1).trans_ne one_ne_zero
  let Z : Cutoffs n hw hχ K r₀ Ω o := {
    U := U
    A := A
    g := v.g
    e := v.e
    w := d.w
    P := d.P
    R := R
    ε := ε
    γ := d.γ
    C := 5*C*L^2
    H := 4*R*(‖B‖ * ‖j‖ / 2)
    b := b
    unit := d.unit
    nonzero := ⟨d.w,hp⟩
    scale := hR
    small := hε
    leading := d.pos
    bound := by positivity
    delta := by simpa [radius] using (hδ 0).2
    amplitude := hamp
    modulus := hmod
    solved := hA
    smooth := normalized_smooth hR.1 hf hu hq
    smoothData := hsA
    potential := hbound
    localized := hloc
    correction := haxis
    center := model_center hJ hR.1 hf hu hs d.toPlane hδ
    logs := v.logs hn hm hR.1 hL hd' hb₁ hd₁
    annulus := fun x y _ i => (v.estimate hR.1 hL hd' hb₁ hd₁ i x y).1
    remainder := fun x y _ i => (v.estimate hR.1 hL hd' hb₁ hd₁ i x y).2 }
  refine ⟨Z,?_,d.toPlane.uniform_C1 riemannian_chart_distance hR.1 hf n hδ hu⟩
  obtain ⟨D,hD,hLip⟩ := d.toPlane.correction_lip riemannian_chart_distance hR.1 hf n hδ
  apply convergesC1_of_increments riemannian_chart_distance hR.1 hD Z.smooth hbound
  intro i x y
  change |(normalized u o R Q (i+1) x - normalized u o R Q i x) -
    (normalized u o R Q (i+1) y - normalized u o R Q i y)| ≤ _
  have he := increment u o R Q i y x
  simp only [centered,Pi.sub_apply] at he
  rw [he]
  exact hLip i x y

end MAKH.ABSharp

open MAKH.AH MAKH.Intrinsic MAKH.TwoPoint MAKH.Mollify MAKH.ABSharp
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace MAKH.AB

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsRiemannianManifold 𝓘(ℝ,V) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField V M} {ωg χ : TwoField V M} {K r₀ : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 160000


open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Metric MAKH.Chart MAKH.Frozen

theorem build_cutoffs_with_C1
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hz : Ω 0 = 0) (o : M) :
    ∃ Z : Cutoffs n hw hχ K r₀ Ω o, ConvergesC1 V Z.U ∧ ∃ H : ℝ, ∀ i x,
      |Z.U i x| + ‖mfderiv I₀ 𝓘(ℝ) (Z.U i) x‖ ≤ H := by
  have : IsContinuousRiemannianBundle V (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=V)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  have hn' : 0 < n := by omega
  let i₀ : Fin n := ⟨0,hn'⟩
  obtain ⟨u,b,hu,hs⟩ := CTW.smooth_exists hd hn' hJ hw hχ hg 0 contMDiff_const
  obtain ⟨d⟩ := chartDiagonal_exists hd hJ hs o i₀
  obtain ⟨a,ha,hv⟩ := columns_near (o:=o) hd hJ hs d.v d.normalized
  obtain ⟨T,hT,hf⟩ := exists_fits (E:=V) o (lt_min ha zero_lt_one)
  obtain ⟨L,hL,hfield⟩ := uniform_fields d hn hJ hu hs hT.1 hf
  obtain ⟨B,hB,hext⟩ := UnitFields.extend d Ω hL
    (show T ∈ Ioc 0 1 from ⟨hT.1,hT.2.trans (min_le_right _ _)⟩) hf riemannian_chart_distance
  obtain ⟨r,C,hlog⟩ := log_bounds (Matrix.PosDef.one (n:=Fin n) (R:=ℂ))
  obtain ⟨R,hR,ε,hε,hδ,hβ,hδ',hamp,hmod⟩ :=
    choose_scales (C:=C) hT.1 hlog.radius hr.1 hB hK hm hz
  have hRT : R ∈ Ioc 0 T := ⟨hR.1,hR.2.trans (min_le_left _ _)⟩
  obtain ⟨q⟩ := hfield Ω R ε hRT hδ
  obtain ⟨p⟩ := hext R hRT ε q
  exact p.cutoffs_with_C1 hd hn hJ hu hs hB hlog ⟨hR.1,hR.2.trans (min_le_right _ _)⟩ hε
    ((closedBall_subset_closedBall hRT.2).trans hf)
    (fun z hmz => hv z (closedBall_subset_closedBall
      (hRT.2.trans (hT.2.trans (min_le_left _ _))) hmz)) hδ hβ hδ' hamp hmod

def SharpSequenceC1 (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (K r₀ : ℝ) (Ω : ℝ → ℝ) (o : M) : Prop :=
  ∃ (U A : ℕ → M → ℝ) (b : ℝ) (τ : ℕ → M → ℝ) (F : M → ℝ) (H : ℝ),
    ConvergesC1 V U ∧
    (∀ i, SmoothClass n hw hχ K r₀ Ω (U i) (A i) b ∧ TraceDensity n hw hχ (U i) (τ i)) ∧
    (∀ i x, |U i x| + ‖mfderiv I₀ 𝓘(ℝ) (U i) x‖ ≤ H) ∧
    TendstoUniformly A F atTop ∧ (∀ x, |F x| ≤ K) ∧ IsDataModulus F Ω r₀ ∧
    Tendsto (fun i => τ i o) atTop atTop ∧
    Tendsto (fun i => hessianSup (E:=V) (U i)) atTop atTop ∧
    ¬ ∃ v c, solution n hw hχ v F c

theorem Cutoffs.sharp_C1
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀))
    (hi : ¬ DiniAt Ω r₀ 1) {o : M}
    (Z : Cutoffs n hw hχ K r₀ Ω o)
    (hu : ConvergesC1 V Z.U)
    (hc1 : ∃ H : ℝ, ∀ i x, |Z.U i x| + ‖mfderiv I₀ 𝓘(ℝ) (Z.U i) x‖ ≤ H) :
    SharpSequenceC1 n hw hχ K r₀ Ω o := by
  obtain ⟨H,hH⟩ := hc1
  have hnn (t : ℝ) (ht : t ∈ Icc 0 r₀) : 0 ≤ Ω t :=
    hz.symm.le.trans (hm (left_mem_Icc.mpr hr.1.le) ht ht.1)
  have ht : Tendsto Ω (𝓝[>] 0) (𝓝 0) := by
    have hh := (hΩ 0 (left_mem_Icc.mpr hr.1.le)).tendsto
    rw [hz] at hh
    exact hh.mono_left (nhdsWithin_le_of_mem
      (mem_of_superset (Ioc_mem_nhdsGT hr.1) Ioc_subset_Icc_self))
  obtain ⟨hdata,F,hconv,ha,hf,hno⟩ := limiting_obstruction hd hn hJ Z.unit Z.scale
    hr.2 Z.small Z.leading Z.bound hm hc hz ht hi Z.delta Z.amplitude Z.modulus
    Z.solved Z.potential Z.localized Z.correction Z.logs Z.annulus Z.remainder
  obtain ⟨⟨τ,hτ,htop⟩,hhess⟩ := trace_hessian_diverge hd hn hJ hg Z.solved
    Z.smooth Z.scale Z.small Z.leading (hm.mono Ioc_subset_Icc_self)
    (fun t h => hnn t (Ioc_subset_Icc_self h)) hi Z.nonzero Z.center
  have hclass (k : ℕ) : SmoothClass n hw hχ K r₀ Ω (Z.U k) (Z.A k) Z.b :=
    ⟨Z.solved k,Z.smooth k,Z.smoothData k,hdata k⟩
  exact ⟨Z.U,Z.A,Z.b,τ,F,H,hu,fun k => ⟨hclass k,hτ k⟩,hH,hconv,ha,hf,htop,hhess,hno⟩


theorem theorem_B_nonDini_C1
    (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hK : 0 < K) (hr : r₀ ∈ Ioc 0 1) (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0) (hΩ : ContinuousOn Ω (Icc 0 r₀))
    (hi : ¬ DiniAt Ω r₀ 1) (o : M) : SharpSequenceC1 n hw hχ K r₀ Ω o := by
  obtain ⟨Z,hu,hZ⟩ := build_cutoffs_with_C1 hd hn hJ hw hχ hg hK hr hm hz o
  exact Cutoffs.sharp_C1 hd hn hJ hw hχ hg hr hm hc hz hΩ hi Z hu hZ

end MAKH.AB
