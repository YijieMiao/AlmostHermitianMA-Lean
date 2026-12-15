module

public import Geometry.KahlerProduct

/-! # Corollary 7.3 for the local potential formulation

The equation is equality of measures on one ball about each point.
The construction of the measure is independent of F. A classical
solution satisfies the equality in every complex frame, and the
converse only uses one spanning frame in each chosen chart. -/

@[expose] public section
noncomputable section
open MeasureTheory MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Strong
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : EndField E M} {ωg : TwoField E M} {m : M} {u F : M → ℝ} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

/-- The chart family is fixed before the data and unknown are introduced. -/
abbrev PotentialCover (J : EndField E M) (ωg : TwoField E M) :=
  ∀ x : M, PotentialBall J ωg x

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- A potential cover can be selected from germs in local holomorphic coordinates. -/
theorem cover_of_potentials
    (hg : ∀ x : M, ∃ p : M, x ∈ (chartAt E p).source ∧
      ∃ (j : E →L[ℝ] E) (ψ : E → ℝ), ∀ᶠ y in 𝓝 (extChartAt I₀ p x),
        inFrame J p y = j ∧ ContDiffAt ℝ ∞ ψ y ∧
        ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) :
    Nonempty (PotentialCover J ωg) := by
  have h (x : M) : Nonempty (PotentialBall J ωg x) := by
    obtain ⟨p,hp,j,ψ,hψ⟩ := hg x
    exact PotentialBall.of_germ p hp j ψ hψ
  exact ⟨fun x => Classical.choice (h x)⟩

/-- Integrability for the mass argument follows from the chosen charts. -/
theorem potential_nijenhuis (a : PotentialCover J ωg) (hJ : IsComplexField J) :
    KahlerMass.NijenhuisZero J := by
  apply KahlerMass.nijenhuis_zero_of_holomorphic (V := E) hJ
  intro p
  let y := extChartAt I₀ p p
  have hy : y ∈ (extChartAt I₀ p).target :=
    mem_of_mem_nhds (extChartAt_target_mem_nhds (I:=I₀) p)
  let c := a ((extChartAt I₀ p).symm y)
  have hq := c.src
  have hmem : changeChart E p c.p y ∈ ball c.z c.R := mem_ball_self c.pos
  refine ⟨changeChart E p c.p,c.j,(change_smooth p c.p hy hq).of_le (by simp),
    change_injective p c.p hy hq,?_⟩
  change ∀ᶠ t in 𝓝 y, ∀ X, _
  filter_upwards [change_near p c.p hy hq,
    (change_smooth p c.p hy hq).continuousAt (isOpen_ball.mem_nhds hmem)] with t ht hb
  intro X
  rw [← c.hol _ (ball_subset_closedBall hb)]
  exact change_intertwines p c.p ht.1 ht.2 J X

variable [FiniteDimensional ℝ E]

namespace PotentialBall
variable (c : PotentialBall J ωg m)

/-- Existence of a complex frame depends only on the background. -/
theorem frame (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) :
    ∃ v : Fin n → E, BT.SpansComplex c.j v := by
  have hz : c.z ∈ (extChartAt I₀ c.p).target := c.dom (mem_closedBall_self c.pos.le)
  have hsq := frame_square hJ c.p hz
  obtain ⟨T,hT⟩ := exists_metric_frame _ hsq _ (form_skew hw c.p c.z)
    (form_type hw c.p hz) (inFrameForm_positive hw c.p hz)
  have ho := frameJ_orthogonal _ hsq _ (form_skew hw c.p c.z) T hT
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq _ hsq T) ho hd
  rw [c.hol c.z (mem_closedBall_self c.pos.le)] at he
  exact ⟨_,adapted_spans T e c.j he⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Classical C² identification on the chosen ball. The determinant
identity is first proved in an adapted frame. The change-of-frame
formula then yields convergence in every frame. -/
theorem classical_approx (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hu : solution n hw hw u F 0) (b : Fin n → E) :
    BT.Approx c.j b c.z c.r (c.lift u) (c.rhs F b) := by
  have hsub := closedBall_subset_ball (x:=c.z) c.opening.2
  have hsub' := hsub.trans ball_subset_closedBall
  have hz : c.z ∈ (extChartAt I₀ c.p).target := c.dom (mem_closedBall_self c.pos.le)
  let q := localPotential E u c.p
  have hdq (y) (hy : y ∈ closedBall c.z c.r) : ContDiffAt ℝ 2 q y :=
    (potential_smoothOn hu.1 c.p (by simp [mfld_simps] :
      (extChartAt I₀ c.p).target ⊆ (chartAt E c.p).target)).contDiffAt
        (extChartAt_target_mem_nhds' (c.dom (hsub' hy)))
  have hcomp (y) (hy : y ∈ closedBall c.z c.r) :=
    bt_compensate c.p (show inFrame J c.p =ᶠ[𝓝 y] fun _ => c.j from
      Filter.eventually_of_mem (closedBall_mem_nhds_of_mem (hsub hy)) c.hol)
      ((c.pot y (hsub' hy)).1.of_le (by simp)) (c.pot y (hsub' hy)).2 (hdq y hy)
  have hd' (y) (hy : y ∈ closedBall c.z c.r) : ContDiffAt ℝ 2 (q+c.ψ) y :=
    (hdq y hy).add ((c.pot y (hsub' hy)).1.of_le (by simp))
  have hp (y) (hy : y ∈ closedBall c.z c.r) (X : E) :
      0 ≤ Jet.d2 (q+c.ψ) y X X + Jet.d2 (q+c.ψ) y (c.j X) (c.j X) := by
    rw [← BT.levi_constant (hd' y hy) (c.square hJ),hcomp y hy,← c.hol y (hsub' hy)]
    by_cases hx : X = 0
    · simp [hx]
    exact mul_nonneg (by norm_num) (local_positive hJ hu c.p (c.dom (hsub' hy)) X hx).le
  have hsq := frame_square hJ c.p hz
  obtain ⟨T,hT⟩ := exists_metric_frame _ hsq _ (form_skew hw c.p c.z)
    (form_type hw c.p hz) (inFrameForm_positive hw c.p hz)
  have ho := frameJ_orthogonal _ hsq _ (form_skew hw c.p c.z) T hT
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq _ hsq T) ho hd
  rw [c.hol c.z (mem_closedBall_self c.pos.le)] at he
  let v := fun i ↦ T (e (.inl i))
  have hv : BT.SpansComplex c.j v := adapted_spans T e c.j he
  have heq (y) (hy : y ∈ closedBall c.z c.r) :
      BT.density c.j v (q+c.ψ) y = c.rhs F v y := by
    have hy' := c.dom (hsub' hy)
    have hey : ∀ i, e (.inr i) = frameJ T (inFrame J c.p y) (e (.inl i)) := by
      rw [c.hol y (hsub' hy)]
      exact he
    have h := (testDensity_det_iff hJ hw hw c.p hy' q T e hey _).mp (local_equation hJ hu c.p hy')
    rw [add_zero,referenceMatrix,testMatrix,c.hol y (hsub' hy),bt_frame _ T e (c.pot y (hsub' hy)).2,
      bt_frame _ T e (hcomp y hy)] at h
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      BT.density,v,rhs] using congrArg Complex.re h
  obtain ⟨d,_,hd'v⟩ := hv.density_factor (c.square hJ) b
  refine (BT.approx_c2 b c.opening.1 hd' hp).congr (fun _ _ => rfl) ?_
  intro y hy
  unfold rhs
  rw [hd'v,hd'v,heq y hy,rhs,mul_left_comm]

/-- Consequently the regular Borel product for a classical solution
agrees with the prescribed volume on the inner ball. -/
theorem classical_product (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) (hu : solution n hw hw u F 0)
    (hb : ∃ B : ℝ, ∀ x, |u x| ≤ B) :
    ∃ hs : BT.LineSubmean c.j (c.lift u) (ball c.z c.r), ∀ v : Fin n → E,
      c.product hJ hu.1.continuous.upperSemicontinuous hb hs v =
        BT.weightedVolume c.z (c.r/2) (c.rhs F v) := by
  have hrep (v : Fin n → E) := by
    obtain ⟨hc,hp⟩ := c.rhs_bounds hJ hw hF v
    exact (BT.approx_iff_measure (c.square hJ) c.opening.1 hc hp).mp
      (c.classical_approx hd hJ hw hu v)
  obtain ⟨hb',hd',_⟩ := hrep 0
  have hs : BT.LineSubmean c.j (c.lift u) (ball c.z c.r) :=
    fun x X hx => hd'.line_submean (c.square hJ) hb' x X
      (fun a ha => ball_subset_closedBall (hx a ha))
  refine ⟨hs,fun v => ?_⟩
  obtain ⟨hc,hp⟩ := c.rhs_bounds hJ hw hF v
  have ha := half_pos c.opening.1
  have har := half_lt_self c.opening.1
  have hmeasure := (BT.submean_and_measures (c.square hJ) c.opening.1 hc hp hb' hd'
    (hrep v).2.2).2 _ ha har
  exact (c.unique_product hJ hu.1.continuous.upperSemicontinuous hb hs v ha har).unique
    (c.product_spec hJ hu.1.continuous.upperSemicontinuous hb hs v) hmeasure

end PotentialBall

variable [MeasurableSpace E] [BorelSpace E]

/-- Weak solutions use ordinary boundedness and upper semicontinuity,
the complex line test in each chart, and equality of the actual measures.
There is no regularizing sequence in the input. -/
def BoundedProduct (n : ℕ) (a : PotentialCover J ωg) (hJ : IsComplexField J) (u F : M → ℝ) : Prop :=
  ∃ (hu : UpperSemicontinuous u) (hb : ∃ B : ℝ, ∀ x, |u x| ≤ B),
    ∀ x, ∃ hs : BT.LineSubmean (a x).j ((a x).lift u) (ball (a x).z (a x).r),
      ∃ v : Fin n → E, BT.SpansComplex (a x).j v ∧
        (a x).product hJ hu hb hs v = BT.weightedVolume (a x).z ((a x).r/2) ((a x).rhs F v)

theorem BoundedProduct.cover {a : PotentialCover J ωg} {hJ : IsComplexField J}
    (h : BoundedProduct n a hJ u F) (hw : IsPositiveForm J ωg) (hF : Continuous F) :
    BoundedLineCover n J ωg u F := by
  obtain ⟨hu,hb,hl⟩ := h
  refine ⟨hu,fun x => ?_⟩
  obtain ⟨hs,v,hv,he⟩ := hl x
  exact (a x).line_cover hJ hw hF hu hb hs v hv he

variable [CompactSpace M]

theorem classical_boundedProduct (hd : Module.finrank ℝ E = 2*n)
    (a : PotentialCover J ωg) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) (hu : solution n hw hw u F 0) :
    BoundedProduct n a hJ u F := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.1.continuous.continuousOn
  have hb : ∃ B : ℝ, ∀ x, |u x| ≤ B :=
    ⟨B,fun x => by simpa only [Real.norm_eq_abs] using hB x (mem_univ _)⟩
  refine ⟨hu.1.continuous.upperSemicontinuous,hb,fun x => ?_⟩
  obtain ⟨hs,he⟩ := (a x).classical_product hd hJ hw hF hu hb
  obtain ⟨v,hv⟩ := (a x).frame hd hJ hw
  exact ⟨hs,v,hv,he v⟩

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M] {R : ℝ} {Ω : ℝ → ℝ}

/-- On a compact Kähler background given by local potentials, ordinary
Dini data give the same normalized solution for the classical equation,
the bounded product equation and the continuous viscosity equation. -/
theorem kahler_product_dini (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (a : PotentialCover J ωg) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg)
    (hmod : IsDataModulus F Ω R) (hi : DiniAt Ω R 1)
    (hm : KahlerMass.Balanced hd hJ hw F) :
    ∃ φ : M → ℝ, solution n hw hw φ F 0 ∧ BoundedProduct n a hJ φ F ∧
      (∀ v b, solution n hw hw v F b ↔ v = φ ∧ b = 0) ∧
      (∀ v b, viscosity n hw hw v F b → v = φ ∧ b = 0) ∧
      ∀ u, (BoundedProduct n a hJ u F ∧ sSup (Set.range u) = 0) ↔ u = φ := by
  have hF := (Mollify.uniform_of_modulus hmod).continuous
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  have hb (x : M) : |F x| ≤ max 0 A := by
    simpa only [Real.norm_eq_abs] using (hA x (mem_univ _)).trans (le_max_right 0 A)
  obtain ⟨⟨_,_,_,_,hs⟩,_⟩ := MAKH.AB.theorem_A hd hn hJ hw hw hg (le_max_left 0 A)
    hmod.1 hmod.2.2.2.1 hmod.2.2.1 hi
  obtain ⟨φ,b,hsol,he,hv,_⟩ := hs F hb hmod
  have hb0 := KahlerMass.b_eq_zero hd hn hJ (potential_nijenhuis a hJ) hw hg hcl hF hsol hm
  subst b
  have hp := classical_boundedProduct hd a hJ hw hF hsol
  refine ⟨φ,hsol,hp,fun v b => ⟨he _ _,?_⟩,hv,fun u => ⟨?_,?_⟩⟩
  · rintro ⟨rfl,rfl⟩
    exact hsol
  · rintro ⟨hu,h0⟩
    exact (kahler_cover_identify hd hn hJ hw hg hcl hF hm hsol (hu.cover hw hF) h0).1
  · rintro rfl
    exact ⟨hp,hsol.2.1⟩

end MAKH.PaperOne
