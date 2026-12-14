module

public import MAKH.TraceForwardCompare
public import MAKH.TraceForwardAffine
public import MAKH.TraceWindowData
public import MAKH.TraceWindowDistance
public import MAKH.GeoPathGlobal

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

set_option maxHeartbeats 3800000 in
/-- Freezing around an arbitrary coordinate point in any fixed chart.
Both derivative bounds are proved from the exterior-power equation and trace.
The first conclusion applies regardless of the size of the unknown H. -/
theorem local_forward (hd : finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (R A T : ℝ) (Ω : ℝ → ℝ) (hi : DiniAt Ω R 1)
    (p : M) (a : V) (ha : a ∈ (extChartAt I₀ p).target) :
    ∃ U ∈ 𝓝 a, ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ H₀ : ℝ, 0 ≤ H₀ → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (φ F : M → ℝ) (b : ℝ) (τ : M → ℝ),
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ A) →
      IsDataModulus F Ω R → TraceDensity n hw hχ φ τ → (⨆ x, τ x) ≤ T →
      (∀ z ∈ U, ∀ X : TangentSpace I₀ ((extChartAt I₀ p).symm z), ‖X‖ = 1 →
        |hessian I₀ φ ((extChartAt I₀ p).symm z) X X| ≤ C₀ + hessianSup (E:=V) φ / 2) ∧
      (hessianSup (E:=V) φ ≤ H₀ → ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ δ →
        ‖Jet.d2 (localPotential V φ p) x - Jet.d2 (localPotential V φ p) y‖ < ε) := by
  by_cases hex : ∃ F : M → ℝ, IsDataModulus F Ω R
  case neg =>
    exact ⟨univ,univ_mem,1,zero_lt_one,fun _ _ _ _ ↦ ⟨1,zero_lt_one,
      fun _ F _ _ _ _ _ hm ↦ (hex ⟨F,hm⟩).elim⟩⟩
  obtain ⟨_,hR,hR',hnn,hm,_,hΩ,_⟩ := hex
  have hnn' : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t := fun _ ht ↦ hnn _ (Ioc_subset_Icc_self ht)
  obtain ⟨G,hG,hgrad⟩ :=
    (global_estimates hd hn hJ hw hχ hg hR hR' (hm.mono Ioc_subset_Icc_self) hnn' hΩ A).2 hi
  have : NeZero (finrank ℝ V) := ⟨by rw [hd]; positivity⟩
  let e := stdOrthonormalBasis ℝ V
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
  obtain ⟨P,hP₀,hbnd⟩ := density_bounds hd hJ hw hχ A
  have hA₀ : 0 ≤ |A|+P+C := by positivity
  obtain ⟨C₀,hC₀,hmain⟩ := local_chain (ι:=Fin n) (Y:=M) e U hc hT₁ hC₁ hη hη₁.le
    hs hs₁ hΛ hsR hD₁.le hK₁ hA₀ hE₀ Ω hm hnn' (dini_one.mp hi)
  refine ⟨U,closedBall_mem_nhds a hs,C₀,hC₀,?_⟩
  intro H₀ hH₀ ε hε
  obtain ⟨δ,hδ,hfrozen⟩ := hmain H₀ hH₀ ε hε
  refine ⟨δ,hδ,?_⟩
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
  have hv (x) (hx : x ∈ U) : |F (ψ x) + b - Q x| ≤ |A| + P + C := by
    have huQ : |Q x| ≤ C := hQ.1 x (hU x hx).1
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add ((hF _).trans (le_abs_self _)) (hbnd φ F b hsol hF).1)) huQ)
  have hk (x) (hx : x ∈ U) (z) (hz : z ∈ ball x s) := hb x hx z (ball_subset_closedBall hz)
  obtain ⟨hjet,huniform⟩ := hfrozen u F ψ Q b E W H hH hmod.2.2.2.2.2.2
    (fun x hx ↦ hW _ (hU x hx).1) hv (fun x hx ↦ hE _ (hU x hx).1)
    (fun x hx z hz ↦ (hu z (hb x hx z hz).1).continuousAt.continuousWithinAt)
    (fun x hx z hz ↦ (hu z (hk x hx z hz).1).of_le (by norm_num))
    (fun x hx z hz ↦ (hd' z (hk x hx z hz).1).1)
    (fun x hx z hz ↦ hψ _ (hk x hx z hz).2 _ (hU x hx).2)
    (fun x hx z hz ↦ (hQ.mono hCC).2 _ (hk x hx z hz).1 _ (hU x hx).1)
    (fun x hx z hz ↦ hEl _ (hk x hx z hz).1 _ (hU x hx).1)
    (fun x hx z hz ↦ (hP.mono hCC).2 _ (hk x hx z hz).1 _ (hU x hx).1)
    (fun x hx z hz ↦ hN _ (hk x hx z hz).1)
    (fun x hx z hz ↦ by
      obtain ⟨h₁,h₂,h₃,_⟩ := he z (hk x hx z hz).1
      exact ⟨h₁,h₂,h₃⟩)
    (fun x hx z hz ↦ (he z (hk x hx z hz).1).2.2.2)
  exact ⟨fun z hz X hX ↦ ((hd' z (hU z hz).1).2.2 X hX).trans (hjet z hz),huniform⟩

end MAKH.TraceForward
