module

public import MAKH.ViscUpperTests
public import MAKH.CTWSolveLinear
public import MAKH.JetTaylor
public import MAKH.ViscStrong
public import MAKH.ViscMatrix
public import MAKH.LeviLimitForms

@[expose] public section

noncomputable section
open Metric Filter Topology Set
namespace MAKH.Strong
open MAKH.Chart
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J₀ : E → E →L[ℝ] E} {Ω : E → Tensor E} {u : E → ℝ}

theorem upper_diagonal_continuous {p : E × E} (hJ : ContDiffAt ℝ 1 J₀ p.1)
    (hω : ContinuousAt Ω p.1) (hu : ContDiffAt ℝ 2 u p.1) :
    ContinuousAt (fun q : E × E ↦ localForm J₀ Ω u q.1 q.2 (J₀ q.1 q.2)) p := by
  have hdc : ContDiffAt ℝ 1 (dc J₀ u) p.1 :=
    ((hu.fderiv_right (m := 1) le_rfl).clm_comp hJ).neg
  have hD : ContinuousAt (fderiv ℝ (dc J₀ u) ∘ Prod.fst) p :=
    (hdc.fderiv_right (m := 0) (by simp)).continuousAt.comp continuousAt_fst
  have hf : ContinuousAt (J₀ ∘ Prod.fst) p := hJ.continuousAt.comp continuousAt_fst
  have hw : ContinuousAt (Ω ∘ Prod.fst) p := hω.comp continuousAt_fst
  have hX : ContinuousAt (fun q : E × E ↦ q.2) p := continuousAt_snd
  have hY := hf.clm_apply hX
  have hZ := hf.clm_apply hY
  simp only [localForm_apply, complexHessian, type11, ddc]
  exact ((hw.clm_apply hX).clm_apply hY).add
    ((((((hD.clm_apply hX).clm_apply hY).sub ((hD.clm_apply hY).clm_apply hX)).add
      (((hD.clm_apply hY).clm_apply hZ).sub ((hD.clm_apply hZ).clm_apply hY))).div_const
        2).div_const 2)

variable [FiniteDimensional ℝ E]


omit [FiniteDimensional ℝ E] in
private theorem unit_to_all (A : Tensor E) (J : E →L[ℝ] E)
    (h : ∀ X ∈ sphere (0:E) 1, 0 < A X (J X)) (X : E) (hX : X ≠ 0) :
    0 < A X (J X) := by
  let Y := ‖X‖⁻¹ • X
  have hY : Y ∈ sphere (0:E) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hX
  have heq : ‖X‖ • Y = X := smul_inv_smul₀ (norm_ne_zero_iff.mpr hX) X
  rw [← heq]
  simp only [map_smul,smul_apply,smul_eq_mul]
  exact mul_pos (norm_pos_iff.mpr hX) (mul_pos (norm_pos_iff.mpr hX) (h Y hY))

theorem positive_near {z : E} (hJ : ContDiffAt ℝ 1 J₀ z)
    (hω : ContinuousAt Ω z) (hu : ContDiffAt ℝ 2 u z)
    (hp : ∀ X, X ≠ 0 → 0 < localForm J₀ Ω u z X (J₀ z X)) :
    ∀ᶠ y in 𝓝 z, ∀ X, X ≠ 0 → 0 < localForm J₀ Ω u y X (J₀ y X) := by
  have h : ∀ᶠ y in 𝓝 z, ∀ X ∈ sphere (0:E) 1, 0 < localForm J₀ Ω u y X (J₀ y X) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro X hX
    exact (upper_diagonal_continuous (p:=(z,X)) hJ hω hu).eventually
      (lt_mem_nhds (hp X (by intro h; simp [h] at hX)))
  exact h.mono fun _ hy ↦ unit_to_all _ _ hy
set_option maxHeartbeats 900000 in

/-- A fixed C² perturbation of a strictly positive solution remains
strictly positive throughout any given compact subset, for sufficiently
small amplitudes. No uniformity in the shape of the perturbation is used. -/
theorem positive_perturbation {s : Set E} (hs : IsCompact s)
    (hJ : ∀ z ∈ s, ContDiffAt ℝ 1 J₀ z) (hω : ∀ z ∈ s, ContinuousAt Ω z)
    (hu : ∀ z ∈ s, ContDiffAt ℝ 2 u z)
    (hp : ∀ z ∈ s, ∀ X, X ≠ 0 → 0 < localForm J₀ Ω u z X (J₀ z X))
    (q : E → ℝ) (hq : ∀ z, ContDiffAt ℝ 2 q z) :
    ∀ᶠ ε in 𝓝 (0:ℝ), ∀ z ∈ s, ∀ X, X ≠ 0 →
      0 < localForm J₀ Ω (u-ε • q) z X (J₀ z X) := by
  let A := fun w : E × E ↦ localForm J₀ Ω u w.1 w.2 (J₀ w.1 w.2)
  let B := fun w : E × E ↦ localForm J₀ (fun _ ↦ 0) q w.1 w.2 (J₀ w.1 w.2)
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ w ∈ s ×ˢ sphere (0:E) 1, 0 < A w - ε * B w := by
    apply (hs.prod (isCompact_sphere _ _)).eventually_forall_of_forall_eventually
    rintro ⟨z,X⟩ ⟨hz,hX⟩
    have ha : ContinuousAt A (z,X) :=
      upper_diagonal_continuous (hJ _ hz) (hω _ hz) (hu _ hz)
    have hb : ContinuousAt B (z,X) :=
      upper_diagonal_continuous (hJ _ hz) continuousAt_const (hq _)
    have hca : ContinuousAt A ((0:ℝ),z,X).2 := ha
    have hcb : ContinuousAt B ((0:ℝ),z,X).2 := hb
    have hc : ContinuousAt (fun w : ℝ × E × E ↦ A w.2 - w.1 * B w.2) (0,z,X) :=
      (hca.comp continuousAt_snd).sub (continuousAt_fst.mul (hcb.comp continuousAt_snd))
    have hf : 0 < A (z,X) - (0:ℝ) * B (z,X) := by
      rw [zero_mul,sub_zero]
      exact hp z hz X (by intro he; simp [he] at hX)
    exact hc.eventually (lt_mem_nhds hf)
  filter_upwards [h] with ε hε
  intro z hz
  apply unit_to_all
  intro X hX
  have hb := hε (z,X) ⟨hz,hX⟩
  simp only [A,B,localForm_apply,_root_.zero_apply,zero_add] at hb
  have hq' : ContDiffAt ℝ 2 (ε • q) z := (hq z).const_smul ε
  rw [show (u - ε • q) = (fun y ↦ u y - (ε • q) y) from rfl, localForm_apply,
    complexHessian_sub (hu z hz) hq'
    (hJ z hz).differentiableAt_one,CTW.complex_smul]
  rwa [← add_sub_assoc]

end MAKH.Strong
end

noncomputable section
open Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff
namespace MAKH.Strong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1300000

/-- Smooth upper approximants at a fixed contact, with the same gradient
and Hessians converging in operator norm to the actual Hessian. -/
theorem smooth_upper_jets {q : E → ℝ} {x : E} (hq : ContDiffAt ℝ 2 q x) :
    ∃ P : ℕ → E → ℝ, (∀ i, ContDiff ℝ ∞ (P i)) ∧
      (∀ i, IsLocalMax (q - P i) x) ∧
      Tendsto (fun i ↦ fderiv ℝ (P i) x) atTop (𝓝 (fderiv ℝ q x)) ∧
      Tendsto (fun i ↦ Jet.d2 (P i) x) atTop (𝓝 (Jet.d2 q x)) := by
  have hinner (v w : E) : metricTensor v w = ⟪v,w⟫ := rfl
  let ε := fun i : ℕ ↦ (1:ℝ)/(i+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A := fun i ↦ Jet.d2 q x + ε i • (metricTensor (E:=E))
  have hsym (i : ℕ) (v w : E) : A i v w = A i w v := by
    have h : Jet.d2 q x v w = Jet.d2 q x w v := hq.isSymmSndFDerivAt (by simp) v w
    simp only [A,_root_.add_apply,_root_.smul_apply,hinner,h,
      real_inner_comm v w]
  let P := fun i ↦ Jet.poly x (q x) (fderiv ℝ q x) (A i)
  refine ⟨P,?_,?_,?_,?_⟩
  · intro i
    unfold P Jet.poly
    fun_prop
  · intro i
    have hi : 0 < ε i := by unfold ε; positivity
    have hd : ContinuousAt (Jet.d2 q) x :=
      ((hq.fderiv_right (m:=1) le_rfl).fderiv_right (m:=0) (by simp)).continuousAt
    have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 q y ∧
        ‖Jet.d2 q y-Jet.d2 q x‖ ≤ ε i/8 := by
      filter_upwards [hq.eventually (by simp),hd.preimage_mem_nhds
        (ball_mem_nhds (Jet.d2 q x) (show 0 < ε i/8 by positivity))] with y hy h
      exact ⟨hy,(dist_eq_norm (Jet.d2 q y) (Jet.d2 q x)).symm.trans_le (mem_ball.mp h).le⟩
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hnear
    filter_upwards [ball_mem_nhds x (half_pos hr)] with y hy
    change q y - P i y ≤ q x - P i x
    by_cases h : y = x
    · rw [h]
    have hdist : 0 < ‖y-x‖ := norm_sub_pos_iff.mpr h
    have hsmall : 2*‖y-x‖ < r := by
      rw [← dist_eq_norm]
      linarith only [mem_ball.mp hy]
    have hh (z) (hz : z ∈ ball x (2*‖y-x‖)) := hb ((mem_ball.mp hz).trans hsmall)
    have hbound := (abs_le.mp (Jet.taylor_error (show 0 < 2*‖y-x‖ by positivity)
      (show 0 ≤ ε i/8 by positivity) (fun z hz ↦ (hh z hz).1) (fun z hz ↦ (hh z hz).2) y
      (by rw [mem_ball,dist_eq_norm]; linarith))).2
    simp only [P,Jet.poly,A,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
      hinner,real_inner_self_eq_norm_sq,sub_self,map_zero] at hbound ⊢
    linarith only [hbound]
  · have h (i) : fderiv ℝ (P i) x = fderiv ℝ q x := by
      rw [(Jet.poly_deriv x (q x) (fderiv ℝ q x) (A i) (hsym i) x).fderiv]
      simp
    simp only [h]
    exact tendsto_const_nhds
  · have h (i) : Jet.d2 (P i) x = A i := Jet.poly_hessian _ _ _ _ (hsym i) _
    simp only [h,A]
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x:=Jet.d2 q x)).add
        (he.smul (tendsto_const_nhds (x:=metricTensor (E:=E))))

end MAKH.Strong
end

noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable [IsManifold 𝓘(ℝ,E) ∞ M] {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {v F : M → ℝ} {b : ℝ}

/-- Local smooth upper-test comparisons suffice at every C² upper
contact whose form is strictly positive at the contact point. -/
theorem PositiveUpper.c2 (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (ht : PositiveUpper n hw hχ v F b)
    (p : M) (z : E) (hz : z ∈ (extChartAt I₀ p).target)
    (q : E → ℝ) (hq : ContDiffAt ℝ 2 q z)
    (hm : IsLocalMax (localPotential E v p - q) z)
    (hp : ∀ X, X ≠ 0 → 0 < localForm (inFrame J p) (inFrameForm ωg p) q z X (inFrame J p z X)) :
    ∃ r, testDensity n hw hχ p z q r ∧ Real.exp (F ((extChartAt I₀ p).symm z) + b) ≤ r := by
  have hs : IsOpen (extChartAt I₀ p).target := by
    simpa [mfld_simps] using (chartAt E p).open_target
  have hJ' : ContDiffAt ℝ 1 (inFrame J p) z :=
    (hs.contDiffOn_iff.mp (hJ.1 p) hz).of_le (by simp)
  have hω := (hs.contDiffOn_iff.mp (hw.1 p) hz).continuousAt
  have hj := frame_square hJ p hz
  obtain ⟨T,hT⟩ := exists_metric_frame _ hj _ (form_skew hχ p z)
    (form_type hχ p hz) (inFrameForm_positive hχ p hz)
  have ho := frameJ_orthogonal _ hj _ (form_skew hχ p z) T hT
  obtain ⟨e,hb⟩ := exists_adapted _ (frameJ_sq _ hj T) ho hd
  apply (upper_test_det_iff hJ hw hχ p hz q T e hb _).mpr
  obtain ⟨P,hsm,hmax,h₁,h₂⟩ := smooth_upper_jets hq
  have hP (i) : ContDiffAt ℝ 2 (P i) z := (hsm i).contDiffAt.of_le (by simp)
  let A := fun u : E → ℝ ↦ localForm (inFrame J p) (inFrameForm ωg p) u z
  have hlim (X Y : E) : Tendsto (fun i ↦ A (P i) X Y) atTop (𝓝 (A q X Y)) := by
    simp only [A,localForm_apply]
    exact tendsto_const_nhds.add
      (Chart.complexHessian_limit hP hq hJ'.differentiableAt_one h₁ h₂ X Y)
  have hdet := frameMatrix_det_limit (A:=fun i ↦ A (P i)) (B:=A q)
    hlim (inFrame J p z) T e
  apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hdet)
  apply Eventually.of_forall
  intro i
  apply (upper_test_det_iff hJ hw hχ p hz (P i) T e hb _).mp
  apply ht p z hz _ (hsm i)
  · filter_upwards [hm,hmax i] with y hy hy'
    change localPotential E v p y - q y ≤ localPotential E v p z - q z at hy
    change q y - P i y ≤ q z - P i z at hy'
    change localPotential E v p y - P i y ≤ localPotential E v p z - P i z
    linarith only [hy,hy']
  · apply positive_near hJ' hω (hP i)
    intro X hX
    have hcmp := Chart.complexHessian_nonpos hj (hq.sub (hP i))
      hJ'.differentiableAt_one (hmax i) X
    erw [Chart.complexHessian_sub hq (hP i) hJ'.differentiableAt_one] at hcmp
    have hpos := hp X hX
    rw [localForm_apply] at hpos ⊢
    exact hpos.trans_le (add_le_add le_rfl (sub_nonpos.mp hcmp))

end MAKH.AH
end
