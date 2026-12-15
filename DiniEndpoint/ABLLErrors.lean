module

public import DiniEndpoint.ABLLRBound
public import DiniEndpoint.ABLLExchange

/-! Bounds for the two error terms using only first and second derivatives of the frame. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology CovariantDerivative
open scoped ContDiff Manifold
namespace MAKH.AB.Cov

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 4096
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {x : M}

open MAKH.GeoPath

variable {C L : ℝ}

theorem curvature_le (hR : CurvatureBound I M C) (A X Y : Field I x) :
    ‖(curvature A X Y).val x‖ ≤ C * ‖A.val x‖ * ‖X.val x‖ * ‖Y.val x‖ :=
  hR x _ _ _

theorem curvature_unit (hC : 1 ≤ C) (hR : CurvatureBound I M C) (A X Y : Field I x)
    (ha : ‖A.val x‖ ≤ 1) (hx : ‖X.val x‖ ≤ 1) (hy : ‖Y.val x‖ ≤ 1) :
    ‖(curvature A X Y).val x‖ ≤ C := by
  have hc : 0 ≤ C := by linarith
  exact (curvature_le hR A X Y).trans (calc
    _ ≤ C * 1 * 1 * 1 := by gcongr
    _ = _ := by ring)

theorem nablaR_le (hC : 1 ≤ C) (hR : CurvatureBound I M C) (A X Y Z : Field I x)
    (hx : ‖X.val x‖ ≤ 1) (hy : ‖Y.val x‖ ≤ 1) (hz : ‖Z.val x‖ ≤ 1)
    (hX : ‖(cov A X).val x‖ ≤ C) (hY : ‖(cov A Y).val x‖ ≤ C)
    (hZ : ‖(cov A Z).val x‖ ≤ C)
    (h0 : ‖(cov A (curvature X Y Z)).val x‖ ≤ C*(1+C)) :
    ‖nablaR A X Y Z‖ ≤ 5*C ^ 2 := by
  have hc : 0 ≤ C := by linarith
  have h1 := curvature_le hR (cov A X) Y Z
  have h2 := curvature_le hR X (cov A Y) Z
  have h3 := curvature_le hR X Y (cov A Z)
  have ha : C * ‖(cov A X).val x‖ * ‖Y.val x‖ * ‖Z.val x‖ ≤ C*C*1*1 := by gcongr
  have hb : C * ‖X.val x‖ * ‖(cov A Y).val x‖ * ‖Z.val x‖ ≤ C*1*C*1 := by gcongr
  have hd : C * ‖X.val x‖ * ‖Y.val x‖ * ‖(cov A Z).val x‖ ≤ C*1*1*C := by gcongr
  rw [nablaR]
  apply (norm_sub_le _ _).trans
  refine le_trans (add_le_add (norm_sub_le _ _) (h3.trans hd)) ?_
  refine le_trans (add_le_add (add_le_add (norm_sub_le _ _) (h2.trans hb)) le_rfl) ?_
  linarith only [h0,h1.trans ha,mul_le_mul_of_nonneg_left hC hc]

theorem errDrift_le (hC : 1 ≤ C) (hl : 0 ≤ L) (hR : CurvatureBound I M C)
    (f : Scalar I x)
    (hH : ∀ X Y, |hessian I f.val x X Y| ≤ L * ‖X‖ * ‖Y‖)
    (hd : ∀ X, |mvfderiv I f.val x X| ≤ L * ‖X‖)
    (V Z : Field I x) (hv : ‖V.val x‖ ≤ 1) (hz : ‖Z.val x‖ ≤ C)
    (h1 : ‖(cov V Z).val x‖ ≤ C) (h2 : ‖second V V Z‖ ≤ C) :
    |errDrift f V Z| ≤ 100*C ^ 3*L := by
  have hc : 0 ≤ C := by linarith
  have he : ‖(curvature V Z V).val x‖ ≤ C*1*C*1 :=
    (curvature_le hR V Z V).trans (by gcongr)
  have hu : |(hess f V (cov V Z)).val x| ≤ L*1*C :=
    (hH (V.val x) ((cov V Z).val x)).trans (by gcongr)
  have hw : |mvfderiv I f.val x (second V V Z)| ≤ L*C :=
    (hd _).trans (by gcongr)
  have hr : |(diff (curvature V Z V) f).val x| ≤ L*(C*1*C*1) :=
    (hd ((curvature V Z V).val x)).trans (by gcongr)
  have hc1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (by decide : 1 ≤ 3)) hl
  have hc2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (by decide : 2 ≤ 3)) hl
  rw [errDrift,abs_le]
  obtain ⟨hu1,hu2⟩ := abs_le.mp hu
  obtain ⟨hw1,hw2⟩ := abs_le.mp hw
  obtain ⟨hr1,hr2⟩ := abs_le.mp hr
  constructor <;> linarith only [hu1,hu2,hw1,hw2,hr1,hr2,hc1,hc2,show 0 ≤ L*C ^ 3 by positivity]

theorem errSecond_le (hC : 1 ≤ C) (hl : 0 ≤ L) (hR : CurvatureBound I M C)
    (hR' : CurvatureSlope I M C) (f : Scalar I x)
    (hH : ∀ X Y, |hessian I f.val x X Y| ≤ L * ‖X‖ * ‖Y‖)
    (hd : ∀ X, |mvfderiv I f.val x X| ≤ L * ‖X‖)
    (V X : Field I x) (hv : ‖V.val x‖ ≤ 1) (hx : ‖X.val x‖ ≤ 1)
    (hV : ∀ Y, (cov Y V).val x = 0) (h1 : ‖(cov V X).val x‖ ≤ C)
    (h2 : ‖second V V X‖ ≤ C) (h3 : ‖(cov X X).val x‖ ≤ C) :
    |errSecond f V X| ≤ 100*C ^ 3*L := by
  have hc : 0 ≤ C := by linarith
  have h0 (Y : Field I x) : ‖(cov Y V).val x‖ ≤ C := by rw [hV,norm_zero]; exact hc
  have hvx := curvature_unit hC hR V X X hv hx hx
  have hxv := curvature_unit hC hR V X V hv hx hv
  have hr : ‖(curvature V X (cov V X)).val x‖ ≤ C*1*1*C :=
    (curvature_le hR V X (cov V X)).trans (by gcongr)
  have hA := nablaR_le hC hR V V X X hv hx hx (h0 V) h1 h1
    (hR' x V V X hv hv hx C hc (h0 V) h1)
  have hb : ‖(cov X (curvature V X V)).val x‖ ≤ C*(1+C) := by
    rw [cov_curvature_swap X X V V,norm_neg]
    exact hR' x X X V hx hx hv C hc h3 (h0 X)
  have hB := nablaR_le hC hR X V X V hv hx hv (h0 X) h3 (h0 X) hb
  have ha : |(hess f (cov V X) (cov V X)).val x| ≤ L*C*C :=
    (hH ((cov V X).val x) ((cov V X).val x)).trans (by gcongr)
  have hb' : |hessian I f.val x (second V V X) (X.val x)| ≤ L*C*1 :=
    (hH _ _).trans (by gcongr)
  have hd' : |(diff (curvature V X (cov V X)) f).val x| ≤ L*(C*1*1*C) :=
    (hd ((curvature V X (cov V X)).val x)).trans (by gcongr)
  have he : |(hess f V (curvature V X X)).val x| ≤ L*1*C :=
    (hH (V.val x) ((curvature V X X).val x)).trans (by gcongr)
  have hg : |(hess f X (curvature V X V)).val x| ≤ L*1*C :=
    (hH (X.val x) ((curvature V X V).val x)).trans (by gcongr)
  have hm : |mvfderiv I f.val x (nablaR V V X X)| ≤ L*(5*C ^ 2) :=
    (hd _).trans (by gcongr)
  have hn : |mvfderiv I f.val x (nablaR X V X V)| ≤ L*(5*C ^ 2) :=
    (hd _).trans (by gcongr)
  have hc1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (by decide : 1 ≤ 3)) hl
  have hc2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC (by decide : 2 ≤ 3)) hl
  rw [errSecond,abs_le]
  rw [abs_le] at ha hb' hd' he hg hm hn
  constructor <;> linarith only [ha,hb',hd',he,hg,hm,hn,hc1,hc2,show 0 ≤ L*C ^ 3 by positivity]

end MAKH.AB.Cov
