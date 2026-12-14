module

public import MAKH.GeoPathEstimate
public import MAKH.GeoPathSecond

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {r : ℝ}

variable {γ : ℝ → M} {x : M}
  {P : ∀ t, TangentSpace I x →ₗ[ℝ] TangentSpace I (γ t)}
  {V : ∀ t, TangentSpace I (γ t)} {S : Set ℝ}

omit [IsRiemannianManifold I M] [I.Boundaryless]

theorem Transport.inner (hP : Transport (I:=I) (x:=x) γ P)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (X Y : TangentSpace I x) :
    inner ℝ (P t X) (P t Y) = inner ℝ X Y := by
  obtain ⟨U,hU⟩ := (hP t ht).1
  rw [hU, hU, U.inner_map_map]

theorem Transport.norm (hP : Transport (I:=I) (x:=x) γ P)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (X : TangentSpace I x) :
    ‖P t X‖ = ‖X‖ := by
  obtain ⟨U,hU⟩ := (hP t ht).1
  rw [hU, U.norm_map]

/-- A short Jacobi field is controlled by its endpoint values. We project
onto a parallel vector agreeing with the field at a maximum of its norm. -/
theorem field_bound (hP : Transport (I:=I) (x:=x) γ P)
    (hS : IsOpen S) (hsub : Icc (0:ℝ) 1 ⊆ S) (hV : IsJacobiFieldOn I γ V S)
    {K d : ℝ} (hc : CurvatureBound I M K) (hK : 0 ≤ K) (hs : K*d^2 ≤ 1/2)
    (hvel : ∀ t ∈ Icc (0:ℝ) 1, ‖curveVelocity I γ t‖ = d) :
    ∀ t ∈ Icc (0:ℝ) 1, ‖V t‖ ≤ 2 * (‖V 0‖ + ‖V 1‖) := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : M ↦ TangentSpace I x)
  have hcont : ContinuousOn (fun s ↦ ‖V s‖ ^ 2) (Icc (0:ℝ) 1) := by
    have ha := hV.contMDiffOn.continuousOn.mono hsub
    simpa only [real_inner_self_eq_norm_sq] using
      (ContinuousOn.inner_bundle (v:=V) (w:=V) ha ha)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont
  have hmax : ∀ s ∈ Icc (0:ℝ) 1, ‖V s‖ ≤ ‖V u‖ :=
    fun s hs' ↦ (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hm hs')
  obtain ⟨U,hU⟩ := (hP u hu).1
  let Z := U.symm (V u)
  have hz : P u Z = V u := (hU _).trans (U.apply_symm_apply _)
  have hn : ‖Z‖ = ‖V u‖ := (hP.norm hu _).symm.trans (congrArg norm hz)
  have h := (projection_slope hP hS hsub hV hc hK (norm_nonneg _) hvel hmax Z hu).2
  dsimp only at h
  rw [hz, real_inner_self_eq_norm_sq,hn] at h
  have ha (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) :
      inner ℝ (V s) (P s Z) ≤ ‖V s‖ * ‖V u‖ := by
    simpa only [hP.norm hs',hn] using (le_abs_self _).trans (abs_real_inner_le_norm (V s) (P s Z))
  have ha₀ := mul_le_mul_of_nonneg_left (ha 0 (left_mem_Icc.mpr zero_le_one))
    (sub_nonneg.mpr hu.2)
  have ha₁ := mul_le_mul_of_nonneg_left (ha 1 (right_mem_Icc.mpr zero_le_one)) hu.1
  have hb := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖V u‖)
  intro t ht
  refine (hmax t ht).trans ?_
  by_cases hu0 : ‖V u‖ = 0
  · rw [hu0]
    positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0))
  have h₀ := mul_le_of_le_one_left (mul_nonneg (norm_nonneg (V 0)) (norm_nonneg (V u)))
    (show 1-u ≤ 1 by linarith [hu.1])
  have h₁ := mul_le_of_le_one_left (mul_nonneg (norm_nonneg (V 1)) (norm_nonneg (V u))) hu.2
  linarith only [(abs_le.mp h).2, ha₀, ha₁, hb, h₀, h₁]

/-- Endpoint estimate for the actual index form. The only geometry
constant in the quadratic error is the curvature bound. -/
theorem index_bound (hP : Transport (I:=I) (x:=x) γ P)
    (hS : IsOpen S) (hsub : Icc (0:ℝ) 1 ⊆ S) (hV : IsJacobiFieldOn I γ V S)
    {K d : ℝ} (hc : CurvatureBound I M K) (hK : 0 ≤ K) (hs : K*d^2 ≤ 1/2)
    (hvel : ∀ t ∈ Icc (0:ℝ) 1, ‖curveVelocity I γ t‖ = d)
    {X Y : TangentSpace I x} (hX : V 0 = P 0 X) (hY : V 1 = P 1 Y) :
    indexForm I γ V V 0 1 ≤ ‖Y-X‖^2 + 4*K*d^2*(‖X‖^2 + ‖Y‖^2) := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hm := field_bound hP hS hsub hV hc hK hs hvel
  rw [hX,hY,hP.norm h₀,hP.norm h₁] at hm
  have hpm := projection_slope hP hS hsub hV hc hK (by positivity) hvel hm
  have hleft := (abs_le.mp (hpm X h₀).1).1
  have hright := (abs_le.mp (hpm Y h₁).1).2
  dsimp only at hleft hright
  rw [hY, hX, hP.inner h₀, hP.inner h₁] at hleft hright
  have hsub' : uIcc (0:ℝ) 1 ⊆ S := by rwa [uIcc_of_le zero_le_one]
  rw [hV.indexForm_eq_inner_sub_inner (W:=V)
    ((hV.contMDiffOn.of_le (by norm_num)).mono hsub') hsub', hX,hY]
  rw [real_inner_self_eq_norm_sq, real_inner_comm Y X] at hright
  rw [real_inner_self_eq_norm_sq] at hleft
  rw [norm_sub_sq_real]
  have hp := mul_nonneg (mul_nonneg hK (sq_nonneg d)) (sq_nonneg (‖X‖ - ‖Y‖))
  linarith only [hleft, hright, hp]

end MAKH.GeoPath
