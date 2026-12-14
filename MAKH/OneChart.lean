module

public import MAKH

@[expose] public section

noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic Bundle Metric Filter Topology Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {u F : M → ℝ} {m : M}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1100000

namespace MAKH.BT

/-- One witness near m. The coordinate center of the ball need not be
the coordinate of m. The background potential and its compatible
holomorphic chart are local to this one witness. -/
def LineCoverAt (n : ℕ) (J : EndField E M) (ωg : TwoField E M) (u F : M → ℝ) (m : M) : Prop :=
  ∃ p : M, m ∈ (chartAt E p).source ∧
    ∃ z : E, ∃ R : ℝ, extChartAt I₀ p m ∈ ball z R ∧
      closedBall z R ⊆ (extChartAt I₀ p).target ∧
      ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z R, inFrame J p y = j) ∧
      ∃ ψ : E → ℝ, (∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ ψ y ∧
        ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) ∧
      LineSubmean j (localPotential E u p + ψ) (ball z R) ∧
      (∃ B : ℝ, ∀ y ∈ ball z R, |(localPotential E u p + ψ) y| ≤ B) ∧
      ∃ v : Fin n → E, SpansComplex j v ∧
      ∀ r : ℝ, 0 < r → r < R →
        Represents j v z r (localPotential E u p + ψ)
          (weightedVolume z r (fun y =>
            Real.exp (F ((extChartAt I₀ p).symm y)) * density j v ψ y))

/-- Shrink by less than the distance to the boundary, so m remains
in the new open ball while the full new closed ball can be regularized. -/
theorem LineCoverAt.cover (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) (hu : UpperSemicontinuous u) (h : LineCoverAt n J ωg u F m) :
    CoverAt n J ωg u F m := by
  obtain ⟨p,hm,z,R,hz,hs,j,he,ψ,hψ,hsub,⟨B,hB⟩,v,hv,hrep⟩ := h
  obtain ⟨r,hmr,hrR⟩ := exists_between (mem_ball.mp hz)
  have hr := dist_nonneg.trans_lt hmr
  have ht := closedBall_subset_ball (x:=z) hrR
  have ht' := ht.trans ball_subset_closedBall
  have hj : ∀ X, j (j X) = -X := by
    rw [← he _ (ball_subset_closedBall hz)]
    exact frame_square hJ p (hs (ball_subset_closedBall hz))
  have hc : UpperSemicontinuousOn (localPotential E u p) (ball z R) :=
    (hu.upperSemicontinuousOn univ).comp
      ((continuousOn_extChartAt_symm p).mono (ball_subset_closedBall.trans hs))
      (fun _ _ => mem_univ _)
  have hc' : ContinuousOn ψ (ball z R) :=
    fun y hy => (hψ y (ball_subset_closedBall hy)).1.continuousAt.continuousWithinAt
  have hd := decreasing_of_submean hj (hc.add hc'.upperSemicontinuousOn)
    ⟨B,hB⟩ hsub hr hrR
  have hpsh : SmoothPSH j ψ (closedBall z R) := by
    refine fun y hy => ⟨(hψ y hy).1,fun X => ?_⟩
    rw [← levi_constant ((hψ y hy).1.of_le (by simp)) hj,(hψ y hy).2]
    by_cases hx : X = 0
    · simp [hx]
    have hpos := inFrameForm_positive hw p (hs hy) X hx
    rw [he y hy] at hpos
    exact mul_nonneg (by norm_num) hpos.le
  have hcont := (bt_chart_density_continuous hF p hs (fun y hy => (hψ y hy).1) j v).mono
    (ball_subset_closedBall.trans ht')
  refine ⟨p,hm,z,r,mem_ball.mpr hmr,ht'.trans hs,j,fun y hy => he y (ht' hy),ψ,
    fun y hy => hψ y (ht' hy),v,hv,?_⟩
  exact (approx_iff_measure hj hr hcont
    (fun y hy => mul_nonneg (Real.exp_pos _).le
      (hpsh.nonneg hj v y (ht' (ball_subset_closedBall hy))))).mpr
    ⟨⟨B,fun y hy => hB y (ht hy)⟩,hd,hrep _ hr hrR⟩

end MAKH.BT

namespace MAKH.PaperOne

/-- Upper semicontinuity and one local line-psh measure witness per point. -/
def BoundedLineCover (n : ℕ) (J : EndField E M) (ωg : TwoField E M) (u F : M → ℝ) : Prop :=
  UpperSemicontinuous u ∧ ∀ m : M, BT.LineCoverAt n J ωg u F m

theorem BoundedLineCover.cover (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) (h : BoundedLineCover n J ωg u F) :
    ∀ m : M, BT.CoverAt n J ωg u F m :=
  fun m => BT.LineCoverAt.cover hJ hw hF h.1 (h.2 m)

end MAKH.PaperOne
end

noncomputable section
open MAKH.AH MAKH.Intrinsic MAKH.Riemannian MAKH.Strong Bundle Filter Metric Set Topology
open scoped Manifold ContDiff
namespace MAKH.BT

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1400000

/-- Only one compatible potential chart is used near a point. No restriction
on the preferred real chart at that point is needed. -/
theorem cover_nijenhuis (hJ : IsComplexField J)
    (h : ∀ m : M, CoverAt n J ωg u F m) : KahlerMass.NijenhuisZero J := by
  apply KahlerMass.nijenhuis_zero_of_holomorphic (V := E) hJ
  intro p
  let y := extChartAt I₀ p p
  have hy : y ∈ (extChartAt I₀ p).target :=
    mem_of_mem_nhds (extChartAt_target_mem_nhds (I:=I₀) p)
  obtain ⟨q,hq,z,R,hz,_,j,hj,_⟩ := h ((extChartAt I₀ p).symm y)
  have hmem : changeChart E p q y ∈ ball z R := hz
  refine ⟨changeChart E p q,j,(change_smooth p q hy hq).of_le (by simp),
    change_injective p q hy hq,?_⟩
  change ∀ᶠ t in 𝓝 y, ∀ X, _
  filter_upwards [change_near p q hy hq,
    (change_smooth p q hy hq).continuousAt (isOpen_ball.mem_nhds hmem)] with t ht hb
  intro X
  rw [← hj _ (ball_subset_closedBall hb)]
  exact change_intertwines p q ht.1 ht.2 J X

end MAKH.BT
end

noncomputable section
open Bundle Filter Topology Set Metric MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {v : Fin n → E}
    {j : E →L[ℝ] E} {ψ q : E → ℝ} {z y : E} {R r : ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1300000

omit [FiniteDimensional ℝ E] in
theorem cover_matrix (A : E →L[ℝ] E) {I : E →L[ℝ] E}
    (hA : ∀ X, A (j X) = I (A X)) (T : E ≃L[ℝ] E)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E) (b : Fin n → E)
    (hb : ∀ i, A (b i) = T (e (.inl i))) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hf : ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = B (A X) (A Y)) :
    frameMatrix I B T e = BT.matrix j b ψ y := by
  ext i k
  simp only [frameMatrix,formMatrix,Matrix.of_apply,formPair,pullForm_apply,
    frameJ_apply,BT.matrix,hf,hA,hb]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg : TwoField E M} {u F : M → ℝ} {c p : M}

omit [FiniteDimensional ℝ E] in
theorem cover_change_test (hJ : IsComplexField J) (ωg : TwoField E M)
    (hy : y ∈ (extChartAt I₀ c).target)
    (hp : (extChartAt I₀ c).symm y ∈ (chartAt E p).source)
    (hq : ContDiff ℝ ∞ q) (X Y : E) :
    localForm (inFrame J c) (inFrameForm ωg c) (q ∘ changeChart E c p) y X Y =
      localForm (inFrame J p) (inFrameForm ωg p) q (changeChart E c p y)
        (fderiv ℝ (changeChart E c p) y X) (fderiv ℝ (changeChart E c p) y Y) := by
  have hj := ((isOpen_extChartAt_target p).contDiffOn_iff.mp (hJ.1 p)
    (change_target c p hp)).differentiableAt (by simp)
  rw [localForm_apply,localForm_apply,change_form c p hy hp]
  apply congrArg (_ + ·)
  exact Chart.complexHessian_transition ((change_smooth c p hy hp).of_le (by simp))
    (hq.contDiffAt.of_le (by simp)) hj
    ((change_near c p hy hp).mono fun _ h => change_intertwines c p h.1 h.2 J) X Y

variable [MeasurableSpace E] [BorelSpace E]

theorem cover_restrict {u f : E → ℝ}
    (h : BT.Approx j v z R u f) (hs : closedBall y r ⊆ ball z R) :
    BT.Approx j v y r u f := by
  obtain ⟨w,B,hw,ha,hb,ht,hm⟩ := h
  have hK := hs.trans ball_subset_closedBall
  refine ⟨w,B,fun k x hx => hw k x (hK hx),fun x hx => ha x (hK hx),
    fun k x hx => hb k x (hK hx),fun x hx => ht x (hK hx),?_⟩
  intro g hg hgs
  have hgs' := hgs.trans (ball_subset_closedBall.trans hs)
  have he (d : E → ℝ) (x : E) (ρ : ℝ) (hsub : tsupport g ⊆ ball x ρ) :
      (∫ t in closedBall x ρ, g t * d t) = ∫ t, g t * d t := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t hnot
    exact mul_eq_zero_of_left (Classical.byContradiction fun hn =>
      hnot (ball_subset_closedBall (hsub (subset_tsupport g hn)))) _
  have hEq (d : E → ℝ) : (∫ t in closedBall y r, g t * d t) =
      ∫ t in closedBall z R, g t * d t := (he d y r hgs).trans (he d z R hgs').symm
  simp_rw [hEq]
  exact hm g hg hgs'


/-- On a chart in the holomorphic cover the test needs to be smooth
only near its point of contact. The chart ball need not be centered
at that point. -/
theorem cover_contact (hJ : IsComplexField J) (hF : Continuous F)
    (hy : y ∈ ball z R)
    (hs : closedBall z R ⊆ (extChartAt I₀ c).target)
    (he : ∀ t ∈ closedBall z R, inFrame J c t = j)
    (hψ : ∀ t ∈ closedBall z R, ContDiffAt ℝ ∞ ψ t ∧
      ∀ X Y, Chart.complexHessian (fun _ => j) ψ t X Y = inFrameForm ωg c t X Y)
    (hv : BT.SpansComplex j v)
    (ha : BT.Approx j v z R (localPotential E u c + ψ)
      (fun t => Real.exp (F ((extChartAt I₀ c).symm t)) * BT.density j v ψ t))
    (hq : ∀ᶠ t in 𝓝 y, ContDiffAt ℝ ∞ q t)
    (hm : IsLocalMax (localPotential E u c - q) y)
    (hp : ∀ᶠ t in 𝓝 y, ∀ X, X ≠ 0 →
      0 < localForm (inFrame J c) (inFrameForm ωg c) q t X (inFrame J c t X))
    (b : Fin n → E) :
    Real.exp (F ((extChartAt I₀ c).symm y)) * BT.density j b ψ y ≤ BT.density j b (q+ψ) y := by
  have hj : ∀ X, j (j X) = -X := by
    rw [← he y (ball_subset_closedBall hy)]
    exact frame_square hJ c (hs (ball_subset_closedBall hy))
  have hR : 0 < R := dist_nonneg.trans_lt (mem_ball.mp hy)
  obtain ⟨hb,hw,hweak⟩ := (BT.approx_iff hj hR).mp ha
  have ha' := (hweak.change_frame
    (a := fun t => Real.exp (F ((extChartAt I₀ c).symm t))) (ψ := ψ) hj hv b).approx hw hb
  obtain ⟨ρ,hρ,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hy)
  have hc := bt_chart_density_continuous hF c hs (ψ:=ψ) (fun t ht => (hψ t ht).1) j b
  have hball : ∀ᶠ t in 𝓝 y, t ∈ closedBall z R :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hy) ball_subset_closedBall
  have hq' : ∀ᶠ t in 𝓝 y, ContDiffAt ℝ ∞ (q+ψ) t :=
    (hq.and hball).mono fun t ht => ht.1.add (hψ t ht.2).1
  have hmax : IsLocalMax ((localPotential E u c + ψ) - (q+ψ)) y := by
    rw [add_sub_add_right_eq_sub]
    exact hm
  apply BT.upper_contact (q:=q+ψ) hj (cover_restrict ha' hsub)
    (hc.mono (hsub.trans ball_subset_closedBall)) hρ hq' _ hmax
  filter_upwards [hball,hball.eventually_nhds,hq,hq',hp] with t ht hnear h₁ h₂ h₃ X
  by_cases hx : X = 0
  · simp [hx]
  have he' : inFrame J c =ᶠ[𝓝 t] fun _ => j := hnear.mono he
  have hpos := h₃ X hx
  rw [he t ht] at hpos
  rw [← BT.levi_constant (h₂.of_le (by simp)) hj,
    bt_compensate c he' ((hψ t ht).1.of_le (by simp)) (hψ t ht).2 (h₁.of_le (by simp))]
  exact mul_nonneg (by norm_num) hpos.le


/-- Local Bedford–Taylor data on one covering chart per point imply
the positive upper contact condition in every preferred real chart.
No constancy of the complex structure in the test chart is used. -/
theorem positiveUpper_of_cover (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hF : Continuous F)
    (h : ∀ m : M, BT.CoverAt n J ωg u F m) :
    PositiveUpper n hw hw u F 0 := by
  intro p z hz q hq hm hp
  obtain ⟨c,hc,x,R,hy,hs,j,he,ψ,hψ,v,hv,ha⟩ := h ((extChartAt I₀ p).symm z)
  let y := extChartAt I₀ c ((extChartAt I₀ p).symm z)
  have hy' : y ∈ closedBall x R := ball_subset_closedBall hy
  have hcy : (extChartAt I₀ c).symm y = (extChartAt I₀ p).symm z :=
    (extChartAt I₀ c).left_inv (by simpa [mfld_simps] using hc)
  have hpy : (extChartAt I₀ c).symm y ∈ (chartAt E p).source := by
    rw [hcy]
    simpa [mfld_simps] using (extChartAt I₀ p).map_target hz
  have hyc := hs hy'
  have hz' : changeChart E c p y = z := by
    rw [changeChart,Function.comp_apply,hcy,(extChartAt I₀ p).right_inv hz]
  have hlim : Tendsto (changeChart E c p) (𝓝 y) (𝓝 z) := by
    exact hz' ▸ (change_smooth c p hyc hpy).continuousAt.tendsto
  have hnear := change_near c p hyc hpy
  have hq' : ∀ᶠ t in 𝓝 y, ContDiffAt ℝ ∞ (q ∘ changeChart E c p) t :=
    hnear.mono fun t ht => hq.contDiffAt.comp t (change_smooth c p ht.1 ht.2)
  have hm' : IsLocalMax (localPotential E u c - q ∘ changeChart E c p) y := by
    have hl (t : E) (ht : t ∈ (extChartAt I₀ c).target)
        (htp : (extChartAt I₀ c).symm t ∈ (chartAt E p).source) :
        localPotential E u c t = localPotential E u p (changeChart E c p t) :=
      congrArg u (change_inverse c p ht htp).self_of_nhds.symm
    filter_upwards [hnear,hlim.eventually hm] with t ht hmt
    simp only [Pi.sub_apply,Function.comp_apply,hl t ht.1 ht.2,hl y hyc hpy,hz']
    exact hmt
  have hp' : ∀ᶠ t in 𝓝 y, ∀ X, X ≠ 0 →
      0 < localForm (inFrame J c) (inFrameForm ωg c) (q ∘ changeChart E c p) t X
        (inFrame J c t X) := by
    filter_upwards [hnear,hlim.eventually hp] with t ht hpt X hX
    rw [cover_change_test hJ ωg ht.1 ht.2 hq,change_intertwines c p ht.1 ht.2]
    exact hpt _ (fun hzero => hX (change_injective c p ht.1 ht.2
      (hzero.trans (map_zero _).symm)))
  let A := fderiv ℝ (changeChart E c p) y
  have hi : Function.Injective A := change_injective c p hyc hpy
  have hsur : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
  have hA (X : E) : A (j X) = inFrame J p z (A X) := by
    simpa only [he y hy',hz'] using change_intertwines c p hyc hpy J X
  have hc₀ : inFrame J c =ᶠ[𝓝 y] fun _ => j :=
    eventually_of_mem (isOpen_ball.mem_nhds (show y ∈ ball x R from hy))
      fun t ht => he t (ball_subset_closedBall ht)
  have hbg (X Y : E) : Chart.complexHessian (fun _ => j) ψ y X Y =
      inFrameForm ωg p z (A X) (A Y) := by
    rw [(hψ y hy').2,change_form c p hyc hpy,hz']
  have htst (X Y : E) : Chart.complexHessian (fun _ => j) (q ∘ changeChart E c p + ψ) y X Y =
      localForm (inFrame J p) (inFrameForm ωg p) q z (A X) (A Y) := by
    rw [bt_compensate c hc₀ ((hψ y hy').1.of_le (by simp)) (hψ y hy').2
      (hq'.self_of_nhds.of_le (by simp)),cover_change_test hJ ωg hyc hpy hq,hz']
  have hj := frame_square hJ p hz
  obtain ⟨T,hT⟩ := exists_metric_frame _ hj _ (form_skew hw p z)
    (form_type hw p hz) (inFrameForm_positive hw p hz)
  have ho := frameJ_orthogonal _ hj _ (form_skew hw p z) T hT
  obtain ⟨e,he'⟩ := exists_adapted _ (frameJ_sq _ hj T) ho hd
  choose b hb using fun i : Fin n => hsur (T (e (.inl i)))
  have hcontact := cover_contact hJ hF hy hs he hψ hv ha hq' hm' hp' b
  rw [hcy] at hcontact
  rw [add_zero, upper_test_det_iff hJ hw hw p hz q T e he', referenceMatrix, testMatrix,
    cover_matrix A hA T e b hb _ hbg,cover_matrix A hA T e b hb _ htst]
  exact hcontact

end MAKH.AH
end

open TauCeti.Manifold MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
noncomputable section
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M] [ConnectedSpace M]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

variable {A R : ℝ} {Ω : ℝ → ℝ}



variable [MeasurableSpace E] [BorelSpace E] {u φ F : M → ℝ} {b : ℝ}

/-- In any real preferred chart the upper-test inequality follows from
the local witness on a chart around the contact point. -/
theorem kahler_cover_identify (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) (hF : Continuous F)
    (hm : KahlerMass.Balanced hd hJ hw F) (hs : solution n hw hw φ F b)
    (hu : BoundedLineCover n J ωg u F) (hnorm : sSup (Set.range u) = 0) :
    u = φ ∧ b = 0 := by
  have hc := hu.cover hJ hw hF
  have hN := BT.cover_nijenhuis hJ hc
  have hb := KahlerMass.b_eq_zero hd hn hJ hN hw hg hcl hF hs hm
  subst b
  exact ⟨AH.upper_unique hd hJ hs hu.1 hnorm (AH.positiveUpper_of_cover hd hJ hw hF hc),rfl⟩

/-- Corollary 4.3 with a single local measure witness per point.
No hypothesis on the other real charts and no separate potential atlas. -/
theorem kahler_cover (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg)
    (hA : 0 ≤ A) (hR : 0 < R) (hΩ : MonotoneOn Ω (Icc 0 R))
    (hnn : ∀ t ∈ Icc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      KahlerMass.Balanced hd hJ hw F →
      ∀ u : M → ℝ, BoundedLineCover n J ωg u F → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        (∀ v c, solution n hw hw v F c → v = u ∧ c = 0) ∧
        (∃! τ, TraceDensity n hw hw u τ ∧
          (⨆ x, |u x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) u x‖) +
            hessianSup (E:=E) u + (⨆ x, τ x) ≤ C) ∧
        ∀ x (X Y : TangentSpace I₀ x),
          |TauCeti.Manifold.hessian I₀ u x X Y| ≤ C*‖X‖*‖Y‖ := by
  obtain ⟨⟨C,hC,hsol,hest⟩,_⟩ := root_dini hd hn hJ hw hw hg hA hR hΩ hnn hi
  refine ⟨C,hC,fun F hf hmod hm u hu hnorm ↦ ?_⟩
  obtain ⟨φ,b,hs,he,_⟩ := hsol F hf hmod
  obtain ⟨rfl,rfl⟩ := kahler_cover_identify hd hn hJ hw hg hcl
    (Mollify.uniform_of_modulus hmod).continuous hm hs hu hnorm
  refine ⟨hs,he,?_⟩
  simpa only [abs_zero,zero_add] using hest u F 0 hs hf hmod

end MAKH.PaperOne
end

noncomputable section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.PaperOne

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000


/-- MA Corollary 4.3, full Hölder exponent for bounded potentials. -/
theorem kahler_cover_holder (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun x : s ↦ x.val
    let K := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      KahlerMass.Balanced hd hJ hw F →
      ∀ u : M → ℝ, BoundedLineCover n J ωg u F → sSup (Set.range u) = 0 →
        solution n hw hw u F 0 ∧
        chartHolder p K e α u ≤ C ∧ ReferenceBounds J ωg ωg C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := holder hd hn hJ hw hw hg
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,fun F hf hhold hm u hu hnorm ↦ ?_⟩
  obtain ⟨φ,b,hs,_,_,hb,hrest⟩ := hsol F hf hhold
  have hc := (Mollify.uniform_of_modulus (Frozen.holder_inputs hH hα F hhold).1).continuous
  obtain ⟨rfl,rfl⟩ := kahler_cover_identify hd hn hJ hw hg hcl hc hm hs hu hnorm
  exact ⟨hs,by simpa only [abs_zero,zero_add] using hb,hrest⟩

end MAKH.PaperOne
end

noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Chart Bundle Set
open scoped NNReal Manifold ContDiff
namespace MAKH.PaperOne

section Translation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {u F : M → ℝ}

set_option maxHeartbeats 1100000

/-- Shifting the local background potential by the opposite constant
keeps the sum, the circular submean inequalities and the measure fixed. -/
theorem BoundedLineCover.translate (h : BoundedLineCover n J ωg u F) (c : ℝ) :
    BoundedLineCover n J ωg (fun x => u x - c) F := by
  refine ⟨?_,?_⟩
  · simp only [sub_eq_add_neg]
    exact h.1.add (continuous_const (y := -c)).upperSemicontinuous
  intro m
  obtain ⟨p,hm,z,R,hz,hs,j,hj,ψ,hψ,hsub,hb,v,hv,hrep⟩ := h.2 m
  refine ⟨p,hm,z,R,hz,hs,j,hj,fun y => ψ y - (-c),?_,?_⟩
  · intro y hy
    refine ⟨(hψ y hy).1.sub contDiffAt_const,?_⟩
    rw [(Chart.shift (fun _ => j) ψ (-c)).2.2]
    exact (hψ y hy).2
  · have ht : localPotential E (fun x => u x - c) p + (fun y => ψ y - (-c)) =
        localPotential E u p + ψ := by
      funext y
      simp only [localPotential,Function.comp_apply,Pi.add_apply]
      ring
    rw [ht]
    refine ⟨hsub,hb,v,hv,?_⟩
    rw [BT.density_translate v j ψ (-c)]
    exact hrep

/-- The supremum is attained by upper semicontinuity on the compact manifold. -/
theorem BoundedLineCover.normalize [CompactSpace M] [Nonempty M]
    (h : BoundedLineCover n J ωg u F) :
    ∃ c : ℝ, BoundedLineCover n J ωg (fun x => u x - c) F ∧
      sSup (range (fun x => u x - c)) = 0 := by
  obtain ⟨p,_,hp⟩ := UpperSemicontinuousOn.exists_isMaxOn univ_nonempty isCompact_univ
    (h.1.upperSemicontinuousOn univ)
  refine ⟨u p,h.translate _,IsGreatest.csSup_eq ?_⟩
  refine ⟨⟨p,sub_self _⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact sub_nonpos.mpr (hp (mem_univ x))

end Translation

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000

/-- Corollary 6.3, Step 3. Start with a bounded potential in one suitable
chart per point. Both the atlas and the bound are independent of the
probability measure. For a potential of mean zero the conclusion applies
to the original potential itself. -/
theorem kahler_cover_holder_mean (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun x : s ↦ x.val
    let K := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      KahlerMass.Balanced hd hJ hw F →
      ∀ u : M → ℝ, BoundedLineCover n J ωg u F →
      ∀ (μ : Measure M) [IsProbabilityMeasure μ],
        let w := fun x => u x - ∫ y, u y ∂μ
        MeanSolution μ n hw hw w F 0 ∧
        (∀ v c, MeanSolution μ n hw hw v F c → v = w ∧ c = 0) ∧
        chartHolder p K e α w ≤ 2*C ∧ ReferenceBounds J ωg ωg C w ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V w (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V w (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := kahler_cover_holder hd hn hJ hw hg hcl
  refine ⟨s,r,hr,hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,?_⟩
  intro F hf hhold hm u hu μ hμ
  obtain ⟨c,hu',hnorm⟩ := hu.normalize
  obtain ⟨hs,h₁,h₂,h₃,h₄⟩ := hsol F hf hhold hm _ hu' hnorm
  have hres := solution_mean_estimates hd hJ hK hs h₁ h₂ h₃ h₄ μ
  dsimp only at hres
  rw [centered_translate μ u c hs.1.continuous] at hres
  exact hres

end MAKH.PaperOne
end
