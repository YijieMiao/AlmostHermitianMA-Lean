module
public import MAKH.TraceForwardLocal
public import Paper.ExactFrozen
/-! Section 6.1. At each centre the fixed chart frame contributes a
constant to the logarithm of the density. Restoring this constant gives a
concave operator with the Riemannian volume normalization. All geometric
bounds precede the solution, centre, matrix increment and radius. -/
@[expose] public section

noncomputable section
open Bundle Manifold Filter Topology Set Metric Module TauCeti.Manifold
open MAKH.Riemannian MAKH.AH MAKH.GeoPath MAKH.TwoPoint
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.TraceForward

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {M : Type*} [MetricSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,V) ∞ V (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
local notation "I₀" => 𝓘(ℝ,V)
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable [CompactSpace M] [ConnectedSpace M] [IsRiemannianManifold 𝓘(ℝ,V) M]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open MAKH.Frozen


open MAKH.Intrinsic
set_option maxHeartbeats 6400000 in
theorem frozen_operator_on_manifold (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1)
    (hR : 0 < R) (hR' : R ≤ 1) (hm : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0))
    (p : M) (a : V) (ha : a ∈ (extChartAt I₀ p).target) (e : OrthonormalBasis (Fin (2*n)) ℝ V) :
    ∃ (G₀ : M → ℝ) (U : Set V) (s Λ κ η Cfr : ℝ),
    (∀ z, realWedge (atCenter ωg z) (center_skew hw z) ^ n =
      Real.exp (G₀ z) • realWedge (atCenter χ z) (center_skew hχ z) ^ n) ∧
    U ∈ 𝓝 a ∧ 0 < s ∧ s ≤ 1 ∧ 0 < Λ ∧ Λ*s ≤ R ∧
    0 < κ ∧ κ < 1 ∧ 0 < η ∧ η < 1 ∧ 1 ≤ Cfr ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      ∀ x ∈ U,
      closedBall x s ⊆ (extChartAt I₀ p).target ∧
      let ψ := (extChartAt I₀ p).symm
      let N := Frozen.hessian e (localPotential V φ p)
      let ℓ := F (ψ x)+b-G₀ (ψ x)
      ∃ op₀ : Matrix (Fin (2*n)) (Fin (2*n)) ℝ → ℝ,
      ConcaveOn ℝ univ op₀ ∧ op₀ (N x) = ℓ ∧
      (∀ P D, Matrix.PosSemidef D →
        κ*η/2*D.trace ≤ op₀ (P+D)-op₀ P ∧ op₀ (P+D)-op₀ P ≤ 1/(2*κ*η)*D.trace) ∧
      (∀ P D, Matrix.IsHermitian D →
        |op₀ (P+D)-op₀ P| ≤ (2*n:ℝ)*(1/(2*κ*η))*‖D‖) ∧
      ∀ t ∈ Ioc 0 s, sSup ((fun z => |op₀ (N z)-ℓ|) '' ball x t) ≤
        Cfr*(Ω (Λ*t)+(1+hessianSup (E:=V) φ)*t) := by
  obtain ⟨G₀,hG₀⟩ := (background_ratio hd hJ hw hχ).exists
  have hnn' : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t := fun _ ht ↦ hnn _ (Ioc_subset_Icc_self ht)
  obtain ⟨G,hG,hgrad⟩ :=
    (global_estimates hd hn hJ hw hχ hg hR hR' (hm.mono Ioc_subset_Icc_self) hnn' hΩ A).2 hi
  have : NeZero (finrank ℝ V) := ⟨by rw [hd]; positivity⟩
  let T' := max 1 T
  have hT : 0 < T' := lt_max_of_lt_left zero_lt_one
  obtain ⟨v,r,η,C,c,T₁,hr,hη,hη₁,hC,hc,hT₁,hsub,hD,hL,hP,hQ,hW,heq⟩ :=
    local_trace_data e hd hJ hw hχ p a ha A T' hT
  let K := closedBall a r
  let j := inFrame J p
  let D := fun z ↦ entries (j z) (inFrameForm ωg p z) v
  let L := fun z ↦ driftMatrix (j z) (fderiv ℝ j z) v
  let W := fun z ↦ columns e (j z) v
  let ψ := (extChartAt I₀ p).symm
  let Q := fun z ↦ -Real.log (entries (j z) (inFrameForm χ p z) v).det.re
  obtain ⟨K₁,B,D₁,hK₁,hB,hD₁,hcomp⟩ := compare_jets p (isCompact_closedBall a r) hsub hG.le
  obtain ⟨C₁,E₀,hCC,hE₀,hcoeff⟩ := affine_bounds e hC hK₁ hB hD hL
  have hC₁ := hC.trans_le hCC
  have : IsContinuousRiemannianBundle V (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=V)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  obtain ⟨Λ,hΛ,Z,hZ,hψ⟩ := local_chart_distance p a ha
  obtain ⟨r₁,hr₁,hsZ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (closedBall_mem_nhds a hr) hZ)
  let s := min (r₁ / 2) (min 1 (R / Λ))
  have hs : 0 < s := by unfold s; positivity
  have hs₁ : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsR : Λ*s ≤ R := (le_div_iff₀' hΛ).mp
    ((min_le_right _ _).trans (min_le_right _ _))
  let U := closedBall a s
  have hb (x) (hx : x ∈ U) (z) (hz : z ∈ closedBall x s) : z ∈ K ∩ Z := by
    apply hsZ
    apply mem_closedBall.mpr
    have hss : s ≤ r₁ / 2 := min_le_left _ _
    linarith only [hss,mem_closedBall.mp hx,mem_closedBall.mp hz,dist_triangle z x a]
  have hU (x) (hx : x ∈ U) : x ∈ K ∩ Z := hb x hx x (mem_closedBall_self hs.le)
  obtain ⟨κ,hκ,hκ₁,hwindow⟩ := uniform_ellipticity (ι:=Fin n) hc hT₁
  let L₀ := (Fintype.card (Fin n) : ℝ)*κ⁻¹
  have hL₀ : 0 ≤ L₀ := mul_nonneg (Nat.cast_nonneg _) (inv_pos.mpr hκ).le
  let Cfr := max 1 (C₁ + L₀ * (C₁ + C₁*C₁))
  refine ⟨G₀,U,s,Λ,κ,η,Cfr,hG₀,closedBall_mem_nhds a hs,hs,hs₁,hΛ,hsR,hκ,hκ₁,hη,hη₁,
    le_max_left _ _,?_⟩
  intro φ F b τ hsol hφ hF hmod ht hτ
  let u := localPotential V φ p
  let E := fun z ↦ D z + L z (fderiv ℝ u z)
  let H := hessianSup (E:=V) φ
  have hH : 0 ≤ H := hessianSup_nonneg hφ
  have hu (z) (hz : z ∈ K) : ContDiffAt ℝ 3 u z := by
    have hx := hsub hz
    have hsm := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) p hx).contMDiffAt (by simp [mfld_simps])
    exact ((hφ _).comp z hsm).contDiffAt.of_le (by simp)
  have hd' := hcomp φ hφ (hgrad φ F b hsol hF hmod).2
  obtain ⟨hE,hEl,hN⟩ := hcoeff u H hH hu (fun z hz ↦ (hd' z hz).1)
    (fun z hz ↦ (hd' z hz).2.1)
  have he := heq φ F b τ hsol hF ht
    (fun x ↦ (trace_le_of_sup hd hJ hφ ht hτ x).trans (le_max_right 1 T))
  intro x hx
  have hxK := (hU x hx).1
  refine ⟨fun z hz => hsub (hb x hx z hz).1,?_⟩
  let N := Frozen.hessian e u
  let ℓ := F (ψ x) + b - G₀ (ψ x)
  let m := Q x - G₀ (ψ x)
  let Φ := fun P => op κ (E x) (W x) P + m
  have hex (y) (hy : y ∈ K) : op κ (E y) (W y) (N y) = F (ψ y)+b-Q y := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := he y hy
    exact (op_exact hκ hκ₁.le (E y) (W y) (hwindow _ h₁ h₂ h₃)).trans
      ((congrArg Real.log h₄).trans (Real.log_exp _))
  have hcenter : Φ (N x) = ℓ := by
    unfold Φ ℓ m
    rw [hex x hxK]
    ring
  refine ⟨Φ,(op_concave hκ hκ₁.le _ _).add_const m,hcenter,?_,?_,?_⟩
  · intro P D' hd'
    unfold Φ
    rw [add_sub_add_right_eq_sub]
    rw [show κ*η/2 = κ*(η/2) by ring,show 1/(2*κ*η) = κ⁻¹*(η⁻¹/2) by field_simp]
    exact op_elliptic hκ hκ₁.le (E x) (hW x hxK) P hd'
  · intro P D' hd'
    unfold Φ
    rw [add_sub_add_right_eq_sub]
    simpa using op_lipschitz_symmetric hκ hκ₁.le hη (E x) (hW x hxK) P hd'
  intro t ht'
  have ht₀ := ht'.1
  have hΛt : Λ*t ≤ R := (mul_le_mul_of_nonneg_left ht'.2 hΛ.le).trans hsR
  refine csSup_le ((nonempty_ball.mpr ht₀).image _) ?_
  rintro _ ⟨z,hz,rfl⟩
  have hzt := (mem_ball.mp hz).le
  have hzk := hb x hx z (mem_closedBall.mpr (hzt.trans ht'.2))
  have hdist : dist (ψ z) (ψ x) ≤ Λ*t := (hψ _ hzk.2 _ (hU x hx).2).trans
    (mul_le_mul_of_nonneg_left hzt hΛ.le)
  have hf := (hmod.2.2.2.2.2.2 _ _ (hdist.trans hΛt)).trans
    (hm ⟨dist_nonneg,hdist.trans hΛt⟩ ⟨by positivity,hΛt⟩ hdist)
  have hQ' := ((hQ.mono hCC).2 z hzk.1 x hxK).trans (mul_le_mul_of_nonneg_left hzt hC₁.le)
  have hP' := (hP.mono hCC).2 z hzk.1 x hxK
  have hsum : ‖E z - E x‖ + ‖project (W z)-project (W x)‖ * ‖N z‖ ≤
      (C₁+C₁*C₁)*(1+H)*t := by
    refine (add_le_add (hEl z hzk.1 x hxK) (mul_le_mul hP' (hN z hzk.1)
      (norm_nonneg _) (mul_nonneg hC₁.le dist_nonneg))).trans ?_
    calc
      _ = (C₁+C₁*C₁)*(1+H)*dist z x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hzt (by positivity)
  have herr := (op_variation hκ hκ₁.le (E z) (E x) (W z) (W x) (N z)).trans
    (mul_le_mul_of_nonneg_left hsum hL₀)
  rw [hex z hzk.1, abs_sub_comm] at herr
  change |Φ (N z)-ℓ| ≤ Cfr*(Ω (Λ*t)+(1+H)*t)
  rw [show Φ (N z)-ℓ = op κ (E x) (W x) (N z)-(F (ψ z)+b-Q z) +
    ((F (ψ z)-F (ψ x))-(Q z-Q x)) by unfold Φ ℓ m; ring]
  refine (abs_add_le _ _).trans ((add_le_add herr ((abs_sub _ _).trans (add_le_add hf hQ'))).trans ?_)
  rw [mul_add Cfr]
  have hleft := le_mul_of_one_le_left (hnn _ ⟨by positivity,hΛt⟩)
    (show 1 ≤ Cfr from le_max_left _ _)
  have hright := mul_le_mul_of_nonneg_right (show C₁+L₀*(C₁+C₁*C₁) ≤ Cfr from le_max_right _ _)
    (show 0 ≤ (1+H)*t by positivity)
  linarith only [hleft,hright,mul_nonneg (mul_nonneg hC₁.le hH) ht₀.le]

end MAKH.TraceForward
