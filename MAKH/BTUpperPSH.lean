module

public import MAKH.BTUpperLocal
public import MAKH.BTWeak

@[expose] public section
noncomputable section

open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg : TwoField E M} {n : ℕ}
    {j : E →L[ℝ] E} {ψ q : E → ℝ} {z : E}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 900000


omit [FiniteDimensional ℝ E] [IsManifold I₀ ∞ M] in
/-- After the background is added, a strictly admissible test is
plurisubharmonic on an open neighbourhood, including at the zero vector. -/
theorem bt_psh (p : M) {r : ℝ} (hr : 0 < r) (hj : ∀ V, j (j V) = -V)
    (he : ∀ y ∈ closedBall z r, inFrame J p y = j)
    (hψ : ∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
      ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y)
    (hq : ContDiff ℝ ∞ q)
    (hp : ∀ᶠ y in 𝓝 z, ∀ X, X ≠ 0 →
      0 < localForm (inFrame J p) (inFrameForm ωg p) q y X (inFrame J p y X)) :
    (∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (q+ψ) y) ∧
      ∀ᶠ y in 𝓝 z, ∀ X, 0 ≤ Jet.d2 (q+ψ) y X X + Jet.d2 (q+ψ) y (j X) (j X) := by
  have hm : ∀ᶠ y in 𝓝 z, y ∈ closedBall z r := closedBall_mem_nhds z hr
  have hq' : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (q+ψ) y :=
    hm.mono fun y hy => hq.contDiffAt.add (hψ y hy).1
  refine ⟨hq',?_⟩
  filter_upwards [hm,hq',hp,hm.eventually_nhds] with y hy hd hpos hnear X
  by_cases hx : X = 0
  · simp [hx]
  have he' : inFrame J p =ᶠ[𝓝 y] fun _ => j := hnear.mono he
  have h := hpos X hx
  rw [he y hy] at h
  rw [← BT.levi_constant (hd.of_le (by simp)) hj,
    bt_compensate p he' ((hψ y hy).1.of_le (by simp)) (hψ y hy).2
      (hq.contDiffAt.of_le (by simp))]
  exact mul_nonneg (by norm_num) h.le

omit [IsManifold I₀ ∞ M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I₀ x)] in
/-- The prescribed chart density is continuous up to the boundary of
the closed comparison ball. -/
theorem bt_chart_density_continuous {F : M → ℝ} (hF : Continuous F) (p : M)
    {r : ℝ} (hs : closedBall z r ⊆ (extChartAt I₀ p).target)
    (hψ : ∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y)
    (j : E →L[ℝ] E) (v : Fin n → E) :
    ContinuousOn (fun y => Real.exp (F ((extChartAt I₀ p).symm y)) * BT.density j v ψ y)
      (closedBall z r) := by
  have h₁ := (hF.comp_continuousOn ((continuousOn_extChartAt_symm p).mono hs)).rexp
  have h₂ : ContinuousOn (BT.density j v ψ) (closedBall z r) :=
    (Complex.continuous_re.comp continuous_id.matrix_det).comp_continuousOn
      (BT.matrix_continuousOn j v fun y hy => (hψ y hy).of_le (by simp))
  exact h₁.mul h₂

end MAKH.AH
