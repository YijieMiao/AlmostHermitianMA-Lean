module
public import DiniEndpoint.ABAUXPath
public import MAKH.SectionTwoCompact

/-!
# Compactness of smooth solutions at bounded positive shifts

The background and an upper bound on the shift are fixed. Only a
uniform Lipschitz bound on the prescribed part of the datum is used.
The resulting compactness constants never enter the dyadic estimates.
-/
@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology
open scoped Manifold ContDiff NNReal
namespace MAKH.AB.Auxiliary
open AH CTW Chart Intrinsic TwoPoint

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {s : ℝ} {F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 170000

private theorem data_modulus (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {L S : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S) (A : ℝ) :
    ∃ Ω : ℝ → ℝ, MonotoneOn Ω (Icc 0 1) ∧ (∀ t ∈ Icc 0 1, 0 ≤ Ω t) ∧
      DiniAt Ω 1 (1/2) ∧ DiniAt Ω 1 1 ∧
      ∀ (u f : M → ℝ) (σ b : ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ u →
        0 < σ → σ ≤ S → (∀ x, |f x| ≤ A) → (∀ x y, |f x - f y| ≤ L * dist x y) →
        solution n hw hw u (fun x => f x + σ*u x) b →
        IsDataModulus (fun x => f x + σ*u x) Ω 1 := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨θ,hθ,hmo,hz,ht,hb⟩ := Abp.modulus_via_h1 hd hJ hw hw hg (3*A)
  let m := fun r => L*r+S*θ r
  have hmn (r) (hr : r ∈ Icc (0:ℝ) 1) : 0 ≤ m r :=
    add_nonneg (mul_nonneg hL hr.1) (mul_nonneg hS (hθ r))
  have hmono : Monotone m := fun _ _ h =>
    add_le_add (mul_le_mul_of_nonneg_left h hL) (mul_le_mul_of_nonneg_left (hmo h) hS)
  have ht' : Tendsto m (𝓝[>] 0) (𝓝 0) := by
    simpa [m] using ((tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ))
      (tendsto_id : Tendsto id (𝓝 (0:ℝ)) (𝓝 0))).const_mul L).add (ht.const_mul S)
  obtain ⟨⟨H,hH,hhalf⟩,_⟩ := global_estimates hd hn hJ hw hw hg zero_lt_one le_rfl
    (hmono.monotoneOn _) (fun _ h => hmn _ (Ioc_subset_Icc_self h)) ht' (3*A)
  let C := L+S*H
  have hC : 0 ≤ C := add_nonneg hL (mul_nonneg hS hH.le)
  have ha : 0 < (1:ℝ)/2 := by norm_num
  refine ⟨fun t => C*t^((1:ℝ)/2),fun _ hx _ _ h => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx.1 h ha.le) hC,fun _ h => mul_nonneg hC (Real.rpow_nonneg h.1 _),
    (power_dini hC zero_lt_one ha ha).1,(power_dini hC zero_lt_one ha zero_lt_one).1,?_⟩
  intro u f σ b hu hσ hσS hA hlip hsol
  have hu' := path_data_bound hd hJ hw hσ hsol hA
  have hinc (x y) {D : ℝ} (hD : |u x-u y| ≤ D) :
      |f x+σ*u x-(f y+σ*u y)| ≤ L * dist x y + S*D := by
    rw [add_sub_add_comm,← mul_sub]
    refine (abs_add_le _ _).trans (add_le_add (hlip x y) ?_)
    rw [abs_mul,abs_of_pos hσ]
    exact mul_le_mul hσS hD (abs_nonneg _) hS
  have hmod : IsDataModulus (fun x => f x + σ*u x) m 1 :=
    ⟨zero_lt_one,le_rfl,hmn,hmono.monotoneOn _,by simp [m,hz],ht',
      fun x y _ => hinc x y (hb ⟨u,hu⟩ _ _ hsol hu' x y)⟩
  have hk := hhalf _ _ _ hsol hu' hmod
  refine ⟨zero_lt_one,le_rfl,fun _ h => mul_nonneg hC (Real.rpow_nonneg h.1 _),
    fun _ hx _ _ h => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 h ha.le) hC,
    by simp,?_,?_⟩
  · have h : Continuous (fun r : ℝ => C*r^((1:ℝ)/2)) :=
      continuous_const.mul (Real.continuous_rpow_const ha.le)
    simpa [Real.zero_rpow ha.ne'] using tendsto_nhdsWithin_of_tendsto_nhds
      (s:=Ioi (0:ℝ)) (h.tendsto 0)
  intro x y hxy
  have hle : dist x y ≤ Real.sqrt (dist x y) := by
    nlinarith [Real.sq_sqrt (dist_nonneg (x:=x) (y:=y)),
      Real.sqrt_nonneg (dist x y), dist_nonneg (x:=x) (y:=y)]
  dsimp only
  rw [← Real.sqrt_eq_rpow,show C = L+S*H from rfl,add_mul,mul_assoc]
  exact (hinc x y (hk x y)).trans (add_le_add (mul_le_mul_of_nonneg_left hle hL) le_rfl)

/-- Sequential compactness also when both the shift and forcing vary.
The limit is smooth if the limiting prescribed part is smooth. -/
theorem compact_shift (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {ι : Type*} [Fintype ι] {p : ι → M} {K : ι → Set E} (hK : CoordinateCover p K)
    {A L S : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hS : 0 ≤ S)
    {φ f : ℕ → M → ℝ} {τ β : ℕ → ℝ}
    (htu : ∀ i, 0 < τ i) (htS : ∀ i, τ i ≤ S) (ht : Tendsto τ atTop (𝓝 s))
    (hf : ∀ i, ContMDiff I₀ 𝓘(ℝ) ∞ (f i)) (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F)
    (ha : ∀ i x, |f i x| ≤ A) (hl : ∀ i x y, |f i x-f i y| ≤ L*dist x y)
    (hf' : ∀ x, Tendsto (fun i => f i x) atTop (𝓝 (F x)))
    (hm : ∀ i, ContMDiff I₀ 𝓘(ℝ) ∞ (φ i))
    (hs : ∀ i, solution n hw hw (φ i) (fun x => f i x+τ i*φ i x) (β i)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (u : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ ChartConvergence p K (φ ∘ σ) u ∧
      ContMDiff I₀ 𝓘(ℝ) ∞ u ∧ solution n hw hw u (fun x => F x+s*u x) b := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  let G := fun i x => f i x+τ i*φ i x
  have hG (i) : ContMDiff I₀ 𝓘(ℝ) ∞ (G i) :=
    (hf i).add ((contMDiff_const (c:=τ i)).mul (hm i))
  have hb (i) : ∀ x, |G i x| ≤ 3*A := path_data_bound hd hJ hw (htu i) (hs i) (ha i)
  obtain ⟨Ω,hmo,hnn,hhalf,hi,hmod⟩ := data_modulus hd hn hJ hw hg hL hS A
  have hmod' (i) : IsDataModulus (G i) Ω 1 :=
    hmod _ _ _ _ (hm i) (htu i) (htS i) (ha i) (hl i) (hs i)
  obtain ⟨T,hT⟩ := Profile.uniform_trace hd hn hJ hw hw hg (3*A) 1 Ω (by positivity)
    zero_lt_one hmo hnn hhalf
  obtain ⟨κ,B,r,m,hκ,_,hB,hr,_,_,hml,he⟩ :=
    Frozen.estimates_of_trace hd hn hJ hw hw hg hK 1 (3*A) T Ω hi
  choose ρ hρ using fun i => (trace_exists hd hJ hw hw (φ i)).exists
  have hest (i) := he _ _ _ _ (hs i) (hm i) (hb i) (hmod' i) (hρ i)
    (hT _ _ _ _ (hG i) (hb i) (hmod' i) (hm i) (hs i) (hρ i))
  obtain ⟨σ,hσ,_,hC⟩ := Abp.solution_subsequence hd hJ hw hw hg (3*A)
    (fun i => ⟨φ i,hm i⟩) G β hs hb
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hC
  have hu (x : M) : Tendsto (fun i => φ (σ i) x) atTop (𝓝 (v x)) :=
    ((ContinuousMap.evalCLM ℝ x).continuous.tendsto v).comp hv
  let g := fun x => F x+s*v x
  have hgl (x : M) : Tendsto (fun i => G (σ i) x) atTop (𝓝 (g x)) :=
    ((hf' x).comp hσ.tendsto_atTop).add ((ht.comp hσ.tendsto_atTop).mul (hu x))
  obtain ⟨_,_,hlim⟩ := solution_ascoli_modulus (ι:=ι) hd hJ hw hw (3*A)
  obtain ⟨δ,hδ,u,b,hb',_,hc,hsol,_⟩ := hlim (φ ∘ σ) (G ∘ σ) (β ∘ σ) g p K κ B r
    (fun _ => m) (fun i => hs (σ i)) (fun i => hb (σ i)) hgl hK hκ
    (fun i => (hest (σ i)).1) hB.le (fun i => (hest (σ i)).2.1) hr (fun _ => hml)
    (fun i a x hx y hy _ => (hest (σ i)).2.2 a x hx y hy)
  have heq : g = (fun x => F x+s*u x) := by
    funext x
    have hux : v x = u x := tendsto_nhds_unique ((hu x).comp hδ.tendsto_atTop)
      (hc.1.tendsto_at x)
    simp only [g,hux]
  rw [heq] at hsol
  exact ⟨σ ∘ δ,hσ.comp hδ,u,b,hb',hc,smooth_solution s hd hn hJ hw hw hF hsol,hsol⟩

theorem path_closed (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hs : 0 < s) (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    IsClosed (parameters n hw s F) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨_,_,_,hK⟩ := exists_coordinateCover (E := E) (M := M)
  obtain ⟨L,hL,hLip⟩ := Mollify.smooth_lipschitz
    (Mollify.riemannian_chart_distance (E:=E) (M:=M)) hF
  obtain ⟨A,hA⟩ := (isCompact_range hF.continuous.abs).bddAbove
  apply IsSeqClosed.isClosed
  intro t t₀ ht hlim
  change ∀ i, ∃ (u : M → ℝ) (b : ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ u ∧
    solution n hw hw u (fun x => (t i:ℝ)*F x+s*u x) b at ht
  choose φ β hm hsol using ht
  let f := fun i x => (t i:ℝ)*F x
  have hf (i) : ContMDiff I₀ 𝓘(ℝ) ∞ (f i) := (contMDiff_const (c:=(t i:ℝ))).mul hF
  have hf' (x : M) : Tendsto (fun i ↦ f i x) atTop (𝓝 ((t₀:ℝ)*F x)) :=
    ((continuous_subtype_val.tendsto _).comp hlim).mul tendsto_const_nhds
  have hB (i x) : |f i x| ≤ max A 0 := by
    rw [show f i x = (t i:ℝ)*F x from rfl,abs_mul,abs_of_nonneg (t i).property.1]
    exact le_max_of_le_left ((mul_le_of_le_one_left (abs_nonneg _) (t i).property.2).trans
      (hA (mem_range_self x)))
  have hl (i x y) : |f i x-f i y| ≤ L*dist x y := by
    unfold f
    rw [← mul_sub,abs_mul,abs_of_nonneg (t i).property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (t i).property.2).trans (hLip x y)
  obtain ⟨_,_,u,b,_,_,hu,he⟩ := compact_shift hd hn hJ hw hg hK
    (le_max_right A 0) hL hs.le (τ:=fun _ => s) (fun _ => hs)
    (fun _ => le_rfl) tendsto_const_nhds hf ((contMDiff_const (c:=(t₀:ℝ))).mul hF)
    hB hl hf' hm hsol
  exact ⟨u,b,hu,he⟩

end MAKH.AB.Auxiliary
