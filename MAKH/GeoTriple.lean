module

public import MAKH.GeoTripleEstimate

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

variable {f : ∀ x : M, TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → TangentSpace 𝓘(ℝ,E) x → ℝ}

variable [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- A scalar function of three tangent vectors that is C¹ in bundle
coordinates changes by at most a uniform constant times the length
travelled by the base along a minimizing segment. -/
theorem parallel_triple_lipschitz [CompactSpace M] (hf : SmoothTriple E f) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : M} {r : ℝ}, dist x y < r →
      (∀ p : M, IsNormalDomain I₀ M p (ball 0 r)) →
      ∀ {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)},
        Transport (x:=x) (I:=I₀) (segment I₀ r x y) P →
        ∀ V X Y : TangentSpace I₀ x, ‖V‖ ≤ 1 → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        ‖f (segment I₀ r x y t) (P t V) (P t X) (P t Y) -
          f (segment I₀ r x y s) (P s V) (P s X) (P s Y)‖ ≤ C * dist x y * ‖t-s‖ := by
  obtain ⟨C,hC,hb⟩ := triple_estimate_uniform hf
  refine ⟨C,hC,?_⟩
  intro x y r hxy hn P hP V X Y hV hX hY s hs t ht
  let γ := segment I₀ r x y
  let g := fun t ↦ f (γ t) (P t V) (P t X) (P t Y)
  have h (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (deriv g a) a ∧ ‖deriv g a‖ ≤ C * dist x y := by
    have hγ : MDifferentiableAt 𝓘(ℝ) I₀ γ a :=
      ((isGeodesicCurveOnFrom_maximalGeodesic x
        (riemannianLog I₀ M x (ball 0 r) y)).isGeodesicCurveOn.contMDiffAt_infty
          (isOpen_geodesicInterval.mem_nhds (short_interval hn hxy ha))).mdifferentiableAt
            (by simp)
    have hv := (hP a ha).2 V
    have hx := (hP a ha).2 X
    have hy := (hP a ha).2 Y
    obtain ⟨d,hd,hd'⟩ := hb _ γ a rfl hγ (fun u ↦ P u V) (fun u ↦ P u X) (fun u ↦ P u Y)
      (hv.1.mdifferentiableAt (by simp)) (hx.1.mdifferentiableAt (by simp))
      (hy.1.mdifferentiableAt (by simp)) hv.2 hx.2 hy.2
      ((hP.norm ha V).trans_le hV) ((hP.norm ha X).trans_le hX) ((hP.norm ha Y).trans_le hY)
    have hsp : ‖curveVelocity I₀ γ a‖ = dist x y := segment_speed hn hxy ha
    have he : deriv g a = d := hd.deriv
    rw [he,← hsp]
    exact ⟨hd,hd'⟩
  exact (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha ↦ (h a ha).1.hasDerivWithinAt) (fun a ha ↦ (h a ha).2) hs ht

/-- Uniform change from the initial value at all intermediate times. -/
theorem parallel_triple_change [CompactSpace M] (hf : SmoothTriple E f) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : M} {r : ℝ}, dist x y < r →
      (∀ p : M, IsNormalDomain I₀ M p (ball 0 r)) →
      ∀ {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)},
        Transport (x:=x) (I:=I₀) (segment I₀ r x y) P →
        ∀ V X Y : TangentSpace I₀ x, ‖V‖ ≤ 1 → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ∀ t ∈ Icc (0:ℝ) 1,
        ‖f (segment I₀ r x y t) (P t V) (P t X) (P t Y) -
          f (segment I₀ r x y 0) (P 0 V) (P 0 X) (P 0 Y)‖ ≤ C * dist x y := by
  obtain ⟨C,hC,h⟩ := parallel_triple_lipschitz hf
  refine ⟨C,hC,?_⟩
  intro x y r hxy hn P hP V X Y hV hX hY t ht
  refine (h hxy hn hP V X Y hV hX hY 0 (left_mem_Icc.mpr zero_le_one) t ht).trans ?_
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1]
  exact mul_le_of_le_one_right (mul_nonneg hC.le dist_nonneg) ht.2

end MAKH.GeoPath
