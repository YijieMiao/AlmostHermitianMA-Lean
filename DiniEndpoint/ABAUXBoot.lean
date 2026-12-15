module
public import MAKH.TraceBootstrap
/-! # Bootstrapping with a zeroth-order term
In the differentiated equation the parameter field is (x,u(x)).
One gain in regularity of u improves the parameter field for the next gain.
-/
@[expose] public section
noncomputable section
open Matrix Metric Set Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff NNReal RealInnerProductSpace
namespace MAKH.AB.Auxiliary
open MAKH.Frozen MAKH.TraceBootstrap MAKH.Boot

variable {V W : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2400000

private theorem compose {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) (B : X →L[ℝ] ℝ)
    {F : Y → ℝ} {x : X} (hf : ContDiffAt ℝ ∞ F (A x)) :
    ContDiffAt ℝ ∞ (fun y => F (A y) - B y) x ∧
      ∀ w, D (fun y => F (A y) - B y) x w = D F (A x) (A w) - B w := by
  refine ⟨(hf.comp x A.contDiff.contDiffAt).sub B.contDiff.contDiffAt,fun w => ?_⟩
  have hd := (((hf.differentiableAt (by simp)).hasFDerivAt.comp x
    A.hasFDerivAt).sub B.hasFDerivAt).fderiv
  exact DFunLike.congr_fun hd w

private theorem smooth_feedback {α : ℝ≥0} (hα₁ : α < 1) (hfirst : FirstStep W α)
    {U : Set W} (ho : IsOpen U) (z : W → V) (u : W → ℝ) (F : Data W V → ℝ)
    (hz : ContDiffOn ℝ ∞ z U) (hu : ContDiffOn ℝ 2 u U)
    (hH : LocalHolder α U (fderiv ℝ (fderiv ℝ u))) (s : ℝ)
    (hzero : ∀ x ∈ U, F (state z u x) = s*u x)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ F (state z u x))
    (he : ∀ x ∈ U, Elliptic F (state z u x)) : ContDiffOn ℝ ∞ u U := by
  let Z := fun x => (z x,u x)
  let P : Data W (V × ℝ) →L[ℝ] Data W V :=
    (ContinuousLinearMap.fst ℝ V ℝ).prodMap (ContinuousLinearMap.id ℝ _)
  let L : Data W (V × ℝ) →L[ℝ] ℝ :=
    s • (ContinuousLinearMap.snd ℝ V ℝ).comp (ContinuousLinearMap.fst ℝ _ _)
  let G := fun a => F (P a) - L a
  have hz' (x) (hx : x ∈ U) : G (state Z u x) = 0 := sub_eq_zero.mpr (hzero x hx)
  have hc (x) (hx : x ∈ U) := compose (X:=Data W (V × ℝ)) (Y:=Data W V)
    (x:=state Z u x) (F:=F) P L (hs x hx)
  have hs' (x) (hx : x ∈ U) : ContDiffAt ℝ ∞ G (state Z u x) := (hc x hx).1
  have he' (x) (hx : x ∈ U) : Elliptic G (state Z u x) := by
    intro v hv
    unfold G
    rw [(hc x hx).2]
    change 0 < D F (state z u x) (0,0,(innerSL ℝ v).smulRight (innerSL ℝ v)) - s * 0
    rw [mul_zero,sub_zero]
    exact he x hx v hv
  have h₂ := reg_two ho hu hH
  have hr (k : ℕ) : Reg α U (k+1) u := by
    induction k with
    | zero => exact h₂.lower hα₁.le ho
    | succ k ih =>
      have hzk : Reg α U (k+1) z :=
        reg_of_cd hα₁.le ho (by simpa only [Nat.cast_succ] using contDiffOn_infty.mp hz (k+2))
      exact (gain k hα₁.le hfirst ho G (hzk.pair ih ho) h₂ hz' hs' he').lower hα₁.le ho
  exact contDiffOn_infty.mpr fun k => ((hr k).lower hα₁.le ho).cd ho

private theorem changeSmooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) : ContDiff ℝ ∞ L := L.contDiff

/-- A first-step difference quotient estimate in one Euclidean model
gives smoothness in every linearly isometric model. -/
private theorem transfer (s : ℝ) (T : W ≃ₗᵢ[ℝ] V)
    {α : ℝ≥0} (hα₁ : α < 1) (hfirst : FirstStep W α)
    {U : Set V} (ho : IsOpen U) (u : V → ℝ) (G : Data V V → ℝ)
    (hu : ContDiffOn ℝ 2 u U) (hH : LocalHolder α U (fderiv ℝ (fderiv ℝ u)))
    (hz : ∀ x ∈ U, G (state id u x) = s*u x)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ G (state id u x))
    (he : ∀ x ∈ U, Elliptic G (state id u x)) : ContDiffOn ℝ ∞ u U := by
  let Y := T ⁻¹' U
  have hY : IsOpen Y := ho.preimage T.continuous
  let w := u ∘ T
  let F := G ∘ changeState T
  have hw : ContDiffOn ℝ 2 w Y := hu.comp T.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hD (x) (hx : x ∈ Y) := ho.contDiffOn_iff.mp hu (show T x ∈ U from hx)
  have hh : LocalHolder α Y (fderiv ℝ (fderiv ℝ w)) := by
    intro x hx
    obtain ⟨s,hs₀,K,hk⟩ := hH (T x) hx
    refine ⟨Y ∩ (T ⁻¹' s),inter_mem (hY.mem_nhds hx) (T.continuousAt.preimage_mem_nhds hs₀),
      K,HolderOnWith.of_dist_le ?_⟩
    intro y hy z hz'
    have h := hk.dist_le (show T y ∈ s from hy.2) (show T z ∈ s from hz'.2)
    rw [T.isometry.dist_eq] at h
    refine (dist_eq_norm (Jet.d2 w y) (Jet.d2 w z)).trans_le ?_
    rw [show w = u ∘ T from rfl,ViscIsometry.norm_d2_sub_comp T (hD y hy.1) (hD z hz'.1)]
    exact (dist_eq_norm (Jet.d2 u (T y)) (Jet.d2 u (T z))).symm.trans_le h
  have hstate (x) (hx : x ∈ Y) :
      changeState T (state T w x) = state id u (T x) := change_state T (hD x hx)
  have hG (x) (hx : x ∈ Y) :
      ContDiffAt ℝ ∞ G (changeState T (state T w x)) := by
    rw [hstate x hx]
    exact hs _ hx
  have hsm : ContDiffOn ℝ ∞ w Y := by
    refine smooth_feedback hα₁ hfirst hY T w F T.contDiff.contDiffOn hw hh s ?_ ?_ ?_
    · intro x hx
      rw [show F = G ∘ changeState T from rfl,Function.comp_apply,hstate x hx]
      exact hz _ hx
    · intro x hx
      exact (hG x hx).comp _ (changeSmooth (X:=Data W V) (Y:=Data V V) (changeState T)).contDiffAt
    · intro x hx
      apply change_elliptic T (hG x hx)
      rw [hstate x hx]
      exact he _ hx
  have him : MapsTo T.symm U Y := fun x hx ↦ show T (T.symm x) ∈ U by simpa using hx
  have hresult := hsm.comp T.symm.contDiff.contDiffOn him
  simpa only [w,Function.comp_assoc, T.self_comp_symm,Function.comp_id] using hresult

open Bundle MAKH.Boot MAKH.AH MAKH.Strong MAKH.Intrinsic
open scoped Manifold RealInnerProductSpace
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ,V) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,V) x)]
  {n : ℕ} {J : EndField V M} {ωg χ : TwoField V M}
local notation "I₀" => 𝓘(ℝ,V)

/-- A real chart equation with a smooth nonlinear residual and strictly
positive rank-one derivatives at the true C²,α solution jets. -/
private theorem data (s₀ : ℝ) (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hs : solution n hw hχ φ (fun x => F x + s₀*φ x) b)
    (p : M) (a : V) (ha : a ∈ (extChartAt I₀ p).target) :
    ∃ (r : ℝ) (α : ℝ≥0) (G : Data V V → ℝ),
      let u := localPotential V φ p
      let U := ball a r
      0 < r ∧ 0 < α ∧ α < 1 ∧ U ⊆ (extChartAt I₀ p).target ∧
      ContDiffOn ℝ 2 u U ∧ LocalHolder α U (fderiv ℝ (fderiv ℝ u)) ∧
      (∀ x ∈ U, G (state id u x) = s₀*u x) ∧
      (∀ x ∈ U, ContDiffAt ℝ ∞ G (state id u x)) ∧
      (∀ x ∈ U, Elliptic G (state id u x)) := by
  obtain ⟨s,hs₀,_,α,K,hα,hα₁,hholder⟩ :=
    holder_solution hd hn hJ hw hχ ((hF.of_le (by simp)).add (contMDiff_const.mul (hs.1.of_le (by norm_num)))) hs p a ha
  let e := stdOrthonormalBasis ℝ V
  obtain ⟨v,r,η,hr,hη,_,heq⟩ := chart_equation_at e hd hJ hw hχ p a ha
  let j := inFrame J p
  let U := ball a (min s r)
  let u := localPotential V φ p
  let W := fun z ↦ columns e (j z) v
  let A := fun z ↦ entries (j z) (inFrameForm ωg p z) v
  let L := fun z ↦ driftMatrix (j z) (fderiv ℝ j z) v
  let f := fun z ↦ F ((extChartAt I₀ p).symm z) + b +
    Real.log (entries (j z) (inFrameForm χ p z) v).det.re
  let G := residual e A L W f
  have hi : U ⊆ closedBall a r := (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
  have hsub : U ⊆ (extChartAt I₀ p).target := fun _ hz ↦ (heq _ (hi hz)).1
  have ho : IsOpen (extChartAt I₀ p).target := by simpa [mfld_simps] using (chartAt V p).open_target
  have hj (z) (hz : z ∈ U) := ho.contDiffOn_iff.mp (hJ.1 p) (hsub hz)
  have hu (z) (hz : z ∈ U) : ContDiffAt ℝ 2 u z :=
    ho.contDiffOn_iff.mp (potential_smoothOn hs.1 p (by simp [mfld_simps])) (hsub hz)
  let Q := fun z ↦ A z + L z (fderiv ℝ u z) + project (W z) (evalHessian e (Jet.d2 u z))
  have he (z) (hz : z ∈ U) : (Q z).PosDef ∧ (Q z).det.re = Real.exp (f z + s₀ * u z) := by
    obtain ⟨hp,hq⟩ := (heq z (hi hz)).2.2.2 φ _ b hs
    refine ⟨hp,hq.trans ?_⟩
    apply congrArg Real.exp
    unfold f u localPotential
    simp only [Function.comp_apply,j]
    ring_nf
    rfl
  have hsm (z) (hz : z ∈ U) : ContDiffAt ℝ ∞ G (state id u z) := by
    have hA := smooth_array (smooth_entry (hj z hz) (ho.contDiffOn_iff.mp (hw.1 p) (hsub hz)) v)
    have hL := ho.contDiffOn_iff.mp (smooth_drift ho (hJ.1 p) v) (hsub hz)
    have hψ := (contMDiffWithinAt_extChartAt_symm_range (n:=∞) p (hsub hz)).contMDiffAt
      (by simp [mfld_simps])
    have hlog := smooth_log_density (hj z hz) (ho.contDiffOn_iff.mp (hχ.1 p) (hsub hz))
      v (heq z (hi hz)).2.1.ne'
    have hf : ContDiffAt ℝ ∞ f z :=
      (((hF _).comp z hψ).contDiffAt.add contDiffAt_const).add hlog
    exact residual_smooth e hA hL (smooth_column e (hj z hz) v) hf (he z hz).1
  refine ⟨min s r,α,G,lt_min hs₀ hr,hα,hα₁,hsub,
    isOpen_ball.contDiffOn_iff.mpr hu,?_,?_,hsm,?_⟩
  · intro z hz
    exact ⟨U,isOpen_ball.mem_nhds hz,K,hholder.mono (ball_subset_ball (min_le_left _ _))⟩
  · intro z hz
    change Real.log (Q z).det.re - f z = s₀ * u z
    rw [(he z hz).2,Real.log_exp,add_sub_cancel_left]
  · intro z hz
    exact residual_elliptic e (hsm z hz) (he z hz).1 hη (heq z (hi hz)).2.2.1

/-- The first step of linear regularity in Euclidean space suffices
for smoothness of every classical solution on the actual manifold. -/
theorem smooth_solution (s₀ : ℝ)
    (hd : Module.finrank ℝ V = 2*n)
    (hn : 0 < n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ F : M → ℝ} {b : ℝ} (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hs : solution n hw hχ φ (fun x => F x + s₀*φ x) b) :
    ContMDiff I₀ 𝓘(ℝ) ∞ φ := by
  let T := (stdOrthonormalBasis ℝ V).repr.symm
  intro p
  obtain ⟨r,α,G,hr,hα,hα₁,_,hu,hh,hz,hsm,he⟩ :=
    data s₀ hd hn hJ hw hχ hF hs p (extChartAt I₀ p p) (mem_extChartAt_target _)
  have h₁ : FirstStep (EuclideanSpace ℝ (Fin (Module.finrank ℝ V))) α := by
    rw [hd,show 2*n = (2*n-1)+1 by omega]
    exact first_step hα hα₁
  have h := transfer s₀ T hα₁ h₁ isOpen_ball _ _ hu hh hz hsm he
  rw [contMDiffAt_iff_source,show Set.range I₀ = Set.univ by simp,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  exact isOpen_ball.contDiffOn_iff.mp h (mem_ball_self hr)

end MAKH.AB.Auxiliary
