module

public import DiniEndpoint.ABLLFourth
public import DiniEndpoint.ABDetScalar

/-! Identifying the moving-frame jets with the intrinsic third and fourth derivatives. -/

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


theorem third_congr (f : Scalar I x) {A B X Y Z W : Field I x}
    (ha : A.val x = B.val x) (hx : X.val x = Y.val x) (hz : Z.val x = W.val x) :
    (third f A X Z).val x = (third f B Y W).val x := by
  have first {A B : Field I x} (he : A.val x = B.val x) (X Y : Field I x) :
      (third f A X Y).val x = (third f B X Y).val x := by
    simp only [third_eq,hess,diff,cov,he]
  have middle {X Y : Field I x} (he : X.val x = Y.val x) (A Z : Field I x) :
      (third f A X Z).val x = (third f A Y Z).val x := by
    have hc : (diff (curvature A X Z) f).val x = (diff (curvature A Y Z) f).val x := by
      simp only [diff,curvature,he]
    linarith only [third_swap f A X Z,third_swap f A Y Z,first he A Z,hc]
  rw [first ha,middle hx,third_symm f B Y Z,middle hz,third_symm f B W Y]

theorem third_zero (f : Scalar I x) (A X Y : Field I x) (h : A.val x = 0) :
    (third f A X Y).val x = 0 := by
  simp only [third_eq,diff,hess,cov,h,map_zero,hessian_zero_left,hessian_zero_right,sub_zero]

theorem third_zero_right (f : Scalar I x) (A X Y : Field I x) (h : Y.val x = 0) :
    (third f A X Y).val x = 0 := by
  have hr : (diff (curvature A Y X) f).val x = 0 := by
    simp only [diff,curvature,h,map_zero,LinearMap.zero_apply]
  linarith only [third_swap f A Y X,third_symm f A X Y,third_zero f Y A X h,hr]

theorem hess_of_pairing_const (A V : Field I x)
    (h0 : ∀ X, (cov X V).val x = 0)
    {c : ℝ} (h : (pairing V V).val =ᶠ[𝓝 x] fun _ => c) :
    inner ℝ (second A A V) (V.val x) = 0 := by
  have he : (pairing (cov A V) V).val =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [h.eventually_nhds,V.smooth.eventually_nhds,A.smooth.eventually_nhds]
      with y hy hV hA
    have hh := diff_pairing (A.atPoint hA) (V.atPoint hV) (V.atPoint hV)
    change mvfderiv I (pairing V V).val y (A.val y) =
      inner ℝ ((cov A V).val y) (V.val y) + inner ℝ (V.val y) ((cov A V).val y) at hh
    change (pairing V V).val =ᶠ[𝓝 y] (fun _ => c) at hy
    rw [hy.mvfderiv_eq,mvfderiv_const,zero_apply,real_inner_comm ((cov A V).val y)] at hh
    exact (add_self_eq_zero.mp hh.symm)
  have hh := diff_pairing A (cov A V) V
  change mvfderiv I (pairing (cov A V) V).val x (A.val x) =
    inner ℝ ((cov A (cov A V)).val x) (V.val x) +
      inner ℝ ((cov A V).val x) ((cov A V).val x) at hh
  rw [he.mvfderiv_eq,mvfderiv_const,zero_apply,h0,inner_zero_right,add_zero] at hh
  rw [second,h0,sub_zero,hh]

theorem fourth_eigen (f : Scalar I x) (A V : Field I x)
    (h0 : ∀ X, (cov X V).val x = 0)
    {c : ℝ} (h : (pairing V V).val =ᶠ[𝓝 x] fun _ => c)
    {l : ℝ} (hV : ∀ Y, hessian I f.val x (V.val x) Y = l * inner ℝ (V.val x) Y) :
    (hess (hess f V V) A A).val x = fourth f A A V V := by
  have h1 := hess_of_pairing_const A V h0 h
  have h2 := hV (second A A V)
  rw [real_inner_comm (second A A V),h1,mul_zero] at h2
  have h3 : (hess f (cov A V) (cov A V)).val x = 0 := by simp [hess,h0]
  rw [second_hess,hessian_symm x (f.smooth.self_of_nhds.of_le (by simp)) (second A A V),
    h2,h3,third_symm f A (cov A V),third_zero_right f A V (cov A V) (h0 A)]
  ring


open Largest

def normalField (N : Normal (I:=I) x) (Y : TangentSpace I x) : Field I x :=
  ⟨N.field Y,N.regular Y⟩

theorem normal_center (N : Normal (I:=I) x) (Y : TangentSpace I x) :
    (normalField N Y).val x = Y := N.center Y

theorem normal_parallel (N : Normal (I:=I) x) (Y : TangentSpace I x) (A : Field I x) :
    (cov A (normalField N Y)).val x = 0 := by
  simp only [cov,normalField,N.parallelAt,zero_apply]

theorem normal_const (N : Normal (I:=I) x) (Y : TangentSpace I x) :
    (pairing (normalField N Y) (normalField N Y)).val =ᶠ[𝓝 x] fun _ => ‖Y‖^2 := by
  filter_upwards [N.norm Y] with y hy
  exact (real_inner_self_eq_norm_sq (N.field Y y)).trans (congrArg (· ^ 2) hy)

variable [I.Boundaryless] [IsRiemannianManifold I M] [CompactSpace M] {v : M → ℝ}
theorem along_entries (N : Normal (I:=I) x) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (X Y Z : TangentSpace I x) :
    (fun t : ℝ => moving v N.frame (t • X) Y Z) =ᶠ[𝓝 0]
    (hess (Scalar.of_global hv x) (normalField N Y) (normalField N Z)).val ∘
      maximalGeodesic I M x X := by
  have ht : Tendsto (fun t : ℝ => t • X) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y:=X))).tendsto (0:ℝ)
  filter_upwards [ht.eventually (ball_mem_nhds _ N.pos)] with t ht'
  have hb : ‖t • X‖ < N.radius := by simpa using ht'
  rewrite [moving_eq hv,N.agrees _ hb,N.agrees _ hb,riemannianExp_smul]
  rfl

theorem third_eq_moving (N : Normal (I:=I) x) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (X Y Z : Field I x) :
    (third (Scalar.of_global hv x) X Y Z).val x =
      fderiv ℝ (moving v N.frame) 0 (X.val x) (Y.val x) (Z.val x) := by
  let f := Scalar.of_global hv x
  let W := normalField N (Y.val x)
  let T := normalField N (Z.val x)
  have he : (third f X Y Z).val x = (third f X W T).val x :=
    third_congr f rfl (N.center _).symm (N.center _).symm
  have hw : (cov X W).val x = 0 := normal_parallel N _ X
  have ht : (cov X T).val x = 0 := normal_parallel N _ X
  have h1 : (hess f (cov X W) T).val x = 0 := by simp [hess,hw]
  have h2 : (hess f W (cov X T)).val x = 0 := by simp [hess,ht]
  change (third f X Y Z).val x = _
  rw [he,third_eq,h1,h2,sub_zero,sub_zero,
    ← entry_first (moving_smooth hv N.pos N.smooth),
    (along_entries N hv _ _ _).deriv_eq]
  exact (scalar_geodesic (hess f W T).smooth (X.val x)).1.symm

theorem fourth_eq_moving (N : Normal (I:=I) x) (hv : ContMDiff I 𝓘(ℝ) ∞ v)
    (X : Field I x) (V : TangentSpace I x) {l : ℝ}
    (hV : ∀ Y, hessian I v x V Y = l * inner ℝ V Y) :
    fourth (Scalar.of_global hv x) X X (normalField N V) (normalField N V) =
      deriv (deriv (fun t : ℝ => ray v N.frame V (t • X.val x))) 0 := by
  let f := Scalar.of_global hv x
  have he := along_entries N hv (X.val x) V V
  simp only [moving_diagonal hv] at he
  rw [he.deriv.deriv_eq,(scalar_geodesic (hess f (normalField N V)
    (normalField N V)).smooth _).2]
  exact (fourth_eigen f X (normalField N V) (normal_parallel N V) (normal_const N V)
    (l:=l) (fun Y => by rw [normal_center]; exact hV Y)).symm

end MAKH.AB.Cov
