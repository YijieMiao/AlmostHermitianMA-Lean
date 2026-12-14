module

public import MAKH.SharpIntrinsicBounds
public import MAKH.CTWZeroIntrinsic
public import MAKH.MollifyMetric

@[expose] public section

/-! MA §4.1. Local exact-exponent recovery directly for normalized
solutions of the exterior-power equation. The chart matrix, drift and
all of their coefficient estimates are constructed in the proof. -/

noncomputable section
namespace MAKH.Sharp
open Matrix Set Metric MAKH.Frozen MAKH.AH MAKH.Mollify Bundle Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator NNReal Manifold ContDiff

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M] [CompactSpace M] [ConnectedSpace M]
  [IsManifold 𝓘(ℝ,(EuclideanSpace ℝ (Fin (m+1)))) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,(EuclideanSpace ℝ (Fin (m+1)))) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,(EuclideanSpace ℝ (Fin (m+1)))) x)]
  [IsRiemannianManifold 𝓘(ℝ,(EuclideanSpace ℝ (Fin (m+1)))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M} {ωg χ : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Choose a geometric radius at the center. On every smaller closed ball
one uniform small-oscillation scale for the Hessian suffices. The threshold
precedes that scale and all choices precede the solution. -/
theorem exact_intrinsic (hd : Module.finrank ℝ V = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (p : M) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ closedBall (chartAt V p p) r₀ ⊆ (chartAt V p).target ∧
    ∀ R : ℝ, 0 < R → R ≤ r₀ →
    ∀ α : ℝ≥0, 0 < α → α < 1 → ∀ (K : ℝ) (B L H : ℝ≥0),
    ∃ t : ℝ, 0 < t ∧ ∀ ρ : ℝ, 0 < ρ → ∃ D : ℝ≥0,
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff 𝓘(ℝ,V) 𝓘(ℝ) 3 φ → (∀ x, |F x| ≤ K) → HolderWith B α F →
      let U := closedBall (chartAt V p p) R
      let u := localPotential V φ p
      (∀ z ∈ U, ‖fderiv ℝ u z‖ ≤ L) →
      (∀ z ∈ U, ‖Jet.d2 u z‖ ≤ H) →
      (∀ x ∈ U, ∀ y ∈ U, dist x y ≤ ρ → ‖Jet.d2 u x - Jet.d2 u y‖ < t) →
      HolderOnWith D α (Jet.d2 u) (closedBall (chartAt V p p) (R/2)) := by
  let e := EuclideanSpace.basisFun d ℝ
  let a := chartAt V p p
  let ψ := (chartAt V p).symm
  obtain ⟨v,r,η,hr,hη,_,heq⟩ := chart_equation e hd hJ hw hχ p
  obtain ⟨Λ,hΛ,_,Z,hZ,hψ⟩ := riemannian_chart_distance (E := V) p
  obtain ⟨s,hs,hsZ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hZ
  let r₀ := min r (min s (1/2))
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have htgt : closedBall a r ⊆ (chartAt V p).target := by
    intro z hz
    simpa [mfld_simps] using (heq z hz).1
  refine ⟨r₀,hr₀,(closedBall_subset_closedBall (min_le_left _ _)).trans htgt,?_⟩
  intro R hR hR₀ α hα hα' K B L H
  obtain ⟨hRr,hRs,hR₂⟩ := (show R ≤ r ∧ R ≤ s ∧ R ≤ 1/2 from
    by simpa only [r₀,le_min_iff] using hR₀)
  have hR₁ : 2*R ≤ 1 := by linarith
  let U := closedBall a R
  have hsub : U ⊆ closedBall a r := closedBall_subset_closedBall hRr
  have hZ' : U ⊆ Z := (closedBall_subset_closedBall hRs).trans hsZ
  let j := inFrame J p
  let W := fun z ↦ columns e (j z) v
  let A := fun z ↦ entries (j z) (inFrameForm ωg p z) v
  let Q := fun z ↦ driftMatrix (j z) (fderiv ℝ j z) v
  let G := fun z ↦ -Real.log (entries (j z) (inFrameForm χ p z) v).det.re
  obtain ⟨C,hC,hA,hQ,hP,hG⟩ := chart_coefficients e p v hJ hw hχ (r:=R)
    (fun z hz ↦ ⟨(heq z (hsub hz)).1,(heq z (hsub hz)).2.1⟩)
  let C₁ := C + C * L + C * H
  have hcc : C ≤ C₁ := by
    unfold C₁
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hc₁ := hC.le.trans hcc
  have hP' : Controlled (fun z ↦ project (W z)) U C₁ := hP.mono hcc
  let T := 1 + (Fintype.card (Fin n) : ℝ) * (C₁ + C₁ * (coordCost d * H))
  have hT : 0 < T := by
    have := coordCost_nonneg d
    unfold T
    positivity
  obtain ⟨C₀,hC₀,h₀⟩ := uniform_zero_order hd hJ hw hχ K
  let c := Real.exp (-(K+C₀+C))
  have hc : 0 < c := Real.exp_pos _
  let B₁ := ((B:ℝ) * Λ ^ (α:ℝ) + C).toNNReal
  obtain ⟨t,ht,hsharp⟩ := exact_ma (Fin n) a hR (by linarith) hc hT hη hc₁
    hα hα' C₀.toNNReal H B₁
  refine ⟨t,ht,?_⟩
  intro ρ hρ
  obtain ⟨D,hD⟩ := hsharp ρ hρ
  refine ⟨D,?_⟩
  intro φ F b hsol hφ hK hF U' u hL hH hosc
  have hu (z : V) (hz : z ∈ U) : ContDiffAt ℝ 3 u z := by
    have hv : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,V) 3 ψ z :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ,V)) (x := p)).contMDiffAt
        ((chartAt V p).open_target.mem_nhds (htgt (hsub hz)))
    exact (hφ.contMDiffAt.comp z hv).contDiffAt
  let E := fun z ↦ A z + Q z (fderiv ℝ u z)
  let f := fun z ↦ F (ψ z) + b - G z
  have hE : Controlled E U C₁ := controlled_affine hC.le hA hQ hu hL hH
  have hf : HolderOnWith B₁ α f U := power_log_ratio hα'.le hC.le (by linarith : 0 ≤ Λ)
    hR₁ hF (fun x hx y hy ↦ by
      rw [← Real.norm_eq_abs]
      exact hG.2 x hx y hy) (fun x hx y hy ↦ hψ x (hZ' hx) y (hZ' hy))
  obtain ⟨hb,hval⟩ := h₀ φ F b hsol hK
  have hU (z : V) (_ : z ∈ U) : |u z| ≤ C₀.toNNReal := by
    obtain ⟨hl,hh⟩ := (hval (ψ z)).1
    exact (abs_le.mpr ⟨hl,hh.trans hC₀.le⟩).trans (Real.le_coe_toNNReal _)
  refine hD u f E W hu hU hH hosc (fun z hz ↦ (heq z (hsub hz)).2.2.1)
    hP'.1 (controlled_power hc₁ hE hR₁ hα'.le)
    (controlled_power hc₁ hP' hR₁ hα'.le) hf ?_
  intro z hz
  have hcoord : hessian e u z = N u z := by
    ext i k
    simp [e,N,hessian]
  have hloc := (heq z (hsub hz)).2.2.2 φ F b hsol
  change (E z + project (W z) (hessian e u z)).PosDef ∧
      (E z + project (W z) (hessian e u z)).det.re =
        Real.exp (F (ψ z) + b + Real.log (entries (j z) (inFrameForm χ p z) v).det.re) at hloc
  rw [hcoord] at hloc
  have he : (E z + project (W z) (N u z)).det.re = Real.exp (f z) := by
    simpa only [f,G,sub_neg_eq_add] using hloc.2
  refine ⟨hloc.1,?_,?_,he⟩
  · rw [he]
    apply Real.exp_le_exp.mpr
    have hg : |G z| ≤ C := by rw [← Real.norm_eq_abs]; exact hG.1 z hz
    unfold f
    linarith only [(abs_le.mp (hK (ψ z))).1,(abs_le.mp hb).1,(abs_le.mp hg).2]
  · exact (trace_from_jet hc₁ (hE.1 z hz) (hP'.1 z hz) (hH z hz)).trans
      (le_add_of_nonneg_left zero_le_one)

end MAKH.Sharp
