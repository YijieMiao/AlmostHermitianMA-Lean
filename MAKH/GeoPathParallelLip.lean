module

public import MAKH.GeoPathScalarEstimate

@[expose] public section

noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.GeoPath

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

local notation "I₀" => 𝓘(ℝ,E)


open MAKH.Riemannian

variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}

variable [IsRiemannianManifold 𝓘(ℝ,E) M]

theorem parallel_pair_change {C : ℝ} (hb : ∀ z : M, AtBound E f z C)
    {x y : M} {r : ℝ} (hxy : dist x y < r)
    (hn : ∀ p : M, IsNormalDomain I₀ M p (ball 0 r))
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)}
    (hP : Transport (x:=x) (I:=I₀) (segment I₀ r x y) P)
    {U : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ y}
    (h0 : ∀ Z, P 0 Z = Z) (h1 : ∀ Z, P 1 Z = U Z)
    (X Y : TangentSpace I₀ x) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖f y (U X) (U Y) - f x X Y‖ ≤ C * dist x y := by
  let γ := segment I₀ r x y
  let g := fun t ↦ f (γ t) (P t X) (P t Y)
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (deriv g t) t ∧ ‖deriv g t‖ ≤ C * dist x y := by
    have hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ t :=
      ((isGeodesicCurveOnFrom_maximalGeodesic x
        (riemannianLog I₀ M x (ball 0 r) y)).isGeodesicCurveOn.contMDiffAt_infty
          (isOpen_geodesicInterval.mem_nhds (short_interval hn hxy ht))).mdifferentiableAt
            (by simp)
    have hx := (hP t ht).2 X
    have hy := (hP t ht).2 Y
    obtain ⟨d,hd,hd'⟩ := hb _ γ t rfl hγ (fun s ↦ P s X) (fun s ↦ P s Y)
      (hx.1.mdifferentiableAt (by simp)) (hy.1.mdifferentiableAt (by simp)) hx.2 hy.2
      ((hP.norm ht X).trans_le hX) ((hP.norm ht Y).trans_le hY)
    have hsp : ‖curveVelocity I₀ γ t‖ = dist x y := segment_speed hn hxy ht
    have he : deriv g t = d := hd.deriv
    rw [he,← hsp]
    exact ⟨hd,hd'⟩
  have hle := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (h t ht).1.hasDerivWithinAt) (fun t ht ↦ (h t ht).2)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hcongr {a b : M} (A B : TangentSpace I₀ a) (D F : TangentSpace I₀ b)
      (he : a = b) (hd : A = D) (hf : B = F) : f a A B = f b D F := by
    subst b; rw [hd,hf]
  have h₀ : g 0 = f x X Y :=
    hcongr _ _ _ _ (starts_ends hn hxy).1 (h0 X) (h0 Y)
  have h₁ : g 1 = f y (U X) (U Y) :=
    hcongr _ _ _ _ (starts_ends hn hxy).2 (h1 X) (h1 Y)
  rw [h₀,h₁,sub_zero,norm_one,mul_one] at hle
  exact hle

/-- The dual estimate for all parallel unit test vectors gives the
norm estimate for a possibly nonlinear map of tangent bundles. -/
theorem parallel_map_change [CompactSpace M]
    (T : ∀ x : M, TangentSpace I₀ x → TangentSpace I₀ x)
    (hf : SmoothPair E (fun x X Y ↦ inner ℝ (T x X) Y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : M} {r : ℝ} (_hxy : dist x y < r)
    (_hn : ∀ p : M, IsNormalDomain I₀ M p (ball 0 r))
    {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)}
    (_hP : Transport (x:=x) (I:=I₀) (segment I₀ r x y) P)
    {U : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ y}
    (_h0 : ∀ Z, P 0 Z = Z) (_h1 : ∀ Z, P 1 Z = U Z)
    (X : TangentSpace I₀ x), ‖X‖ ≤ 1 →
      ‖U.symm (T y (U X)) - T x X‖ ≤ C * dist x y := by
  obtain ⟨C,hC,hb⟩ := estimate_uniform hf
  refine ⟨C,hC,?_⟩
  intro x y r hxy hn P hP U h0 h1 X hX
  let Z := U.symm (T y (U X)) - T x X
  by_cases hz : Z = 0
  · change ‖Z‖ ≤ _
    rw [hz,norm_zero]
    positivity
  have hnz := norm_pos_iff.mpr hz
  let Y := ‖Z‖⁻¹ • Z
  have hy : ‖Y‖ = 1 := by
    rw [show Y = ‖Z‖⁻¹ • Z from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hnz),
      inv_mul_cancel₀ hnz.ne']
  have h := parallel_pair_change hb hxy hn hP h0 h1 X Y hX hy.le
  have h' : inner ℝ (T y (U X)) (U Y) = inner ℝ (U.symm (T y (U X))) Y := by
    rw [← U.inner_map_map (U.symm (T y (U X))) Y,U.apply_symm_apply]
  rw [h',← inner_sub_left] at h
  have he : inner ℝ Z Y = ‖Z‖ := by
    unfold Y
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  change ‖inner ℝ Z Y‖ ≤ _ at h
  rw [he, Real.norm_of_nonneg hnz.le] at h
  exact h

end MAKH.GeoPath
