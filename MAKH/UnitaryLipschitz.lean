module

public import MAKH.UnitaryTensor
public import MAKH.GeoTripleCLM

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1200000 in
/-- In a parallel frame along a short minimizing segment, the derivative
of the complex structure in the velocity direction changes quadratically
in the segment length. The estimate includes constant segments. -/
theorem nablaJ_lipschitz [CompactSpace M] [IsRiemannianManifold I₀ M]
    (J : EndField E M) (hJ : IsComplexField J) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : M} {r : ℝ}, dist x y < r →
      (∀ p : M, IsNormalDomain I₀ M p (ball 0 r)) →
      ∀ {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)},
        Transport (x:=x) (I:=I₀) (segment I₀ r x y) P →
        ∀ (D : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x)
          (v : TangentSpace I₀ x), ‖v‖ = dist x y →
        (∀ t ∈ Icc (0:ℝ) 1, ∀ X Y,
          ⟪D t X,Y⟫ = ⟪nablaJ J (segment I₀ r x y t) (P t v) (P t X),P t Y⟫) →
        ContinuousOn D (Icc 0 1) ∧ ∀ t ∈ Icc (0:ℝ) 1, ‖D t - D 0‖ ≤ C * (dist x y)^2 := by
  obtain ⟨C,hC,h⟩ := parallel_triple_lipschitz (smoothTriple_nablaJ J hJ)
  refine ⟨C,hC,?_⟩
  intro x y r hxy hn P hP D v hv hd
  let V := ‖v‖⁻¹ • v
  have hV : ‖V‖ ≤ 1 := by
    by_cases hz : v = 0
    · simp [V,hz]
    simp [V,norm_smul,hz]
  have hv' : v = dist x y • V := by
    rw [← hv]
    by_cases hz : v = 0
    · simp [V,hz]
    exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) v).symm
  have hdiff (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      ‖D t - D s‖ ≤ C * (dist x y)^2 * ‖t-s‖ := by
    refine clm_norm_of_inner (by positivity) ?_
    intro X Y hX hY
    have h0 := h hxy hn hP V X Y hV hX hY s hs t ht
    rw [_root_.sub_apply,inner_sub_left,hd t ht,hd s hs,hv',
      map_smul (P t) (dist x y) V,map_smul (P s) (dist x y) V,
      map_smul (nablaJ J (segment I₀ r x y t)),map_smul (nablaJ J (segment I₀ r x y s)),
      _root_.smul_apply,_root_.smul_apply,
      real_inner_smul_left,real_inner_smul_left,← mul_sub,norm_mul,
      Real.norm_of_nonneg dist_nonneg]
    exact (mul_le_mul_of_nonneg_left h0 dist_nonneg).trans_eq (by ring)
  constructor
  · suffices hl : LipschitzOnWith ⟨C * (dist x y)^2,by positivity⟩ D (Icc 0 1) from hl.continuousOn
    apply LipschitzOnWith.of_dist_le_mul
    intro t ht s hs
    rw [dist_eq_norm,dist_eq_norm]
    exact hdiff s hs t ht
  · intro t ht
    refine (hdiff 0 (left_mem_Icc.mpr zero_le_one) t ht).trans ?_
    rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (by positivity) ht.2

end MAKH.GeoPath
