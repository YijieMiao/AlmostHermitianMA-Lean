module
public import Geometry.Section42
/-! Section 4.2. The two real components of the complex direction carry
the factor 1/√2. Parseval identifies the resulting row energy for every
real orthonormal basis of the tangent space. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold

namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "b" => base (I:=I₀)
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

theorem complex_column_square (a c : ℝ) :
    ‖((a:ℂ)-Complex.I*(c:ℂ))/(Real.sqrt 2:ℂ)‖^2 = (a^2+c^2)/2 := by
  rw [norm_div,div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [pow_two]

omit [IsRiemannianManifold I₀ M] [CompactSpace M] in
theorem DiagonalGauge.column_square {ι : Type*} [Fintype ι] (q : DiagonalGauge n J ωg u F x)
    (e : OrthonormalBasis ι ℝ (TangentSpace I₀ x)) (i : Fin n) :
    (q.rowSize i)^2 = ∑ j, ‖((hessian I₀ u x (q.col i) (e j) : ℂ) -
      Complex.I*(hessian I₀ u x (J x (q.col i)) (e j) : ℂ))/(Real.sqrt 2:ℂ)‖^2 := by
  let B := CovariantDerivative.leviCivitaConnection I₀ M (mgradient I₀ u) x
  have h (X : TangentSpace I₀ x) : (∑ j, (hessian I₀ u x X (e j))^2) = ‖B X‖^2 := by
    simp_rw [hessian_def]
    have he := e.sum_sq_norm_inner_left (B X)
    simp only [Real.norm_eq_abs, sq_abs] at he
    exact he
  simp_rw [complex_column_square]
  rw [← Finset.sum_div,Finset.sum_add_distrib,h,h]
  exact Real.sq_sqrt (by positivity)

/-- The gradient inequality in the complex notation of the manuscript. -/
theorem gradient_inequality_in_columns [ConnectedSpace M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P t : ℝ) (f v w : M → ℝ) (x : M),
      0 < P → 0 < t → ContMDiff I₀ 𝓘(ℝ) 2 f → ContMDiff I₀ 𝓘(ℝ) 2 w →
      Auxiliary.LogVolume n hw v (fun y => f y + (v y - w y)/t) →
      ‖mvfderiv I₀ v x‖ ≤ 2*√P →
      ∃ Q : DiagonalGauge n J ωg v (fun y => f y + (v y - w y)/t) x,
      ∀ (ι : Type) [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I₀ x)),
        let U := mgradient I₀ v x
        let H := hessian I₀ v x
        let R := fun i => ∑ j, ‖((H (Q.col i) (e j) : ℂ) -
          Complex.I*(H (J x (Q.col i)) (e j) : ℂ))/(Real.sqrt 2:ℂ)‖^2
        let dQ := fderiv ℝ (b (speed E v) x) 0
        (∑ i, (Q.g i)⁻¹ * R i) - C * P * Q.mass - 2 * |mvfderiv I₀ f x U| -
          2 * |mvfderiv I₀ v x U - mvfderiv I₀ w x U|/t ≤ Q.L (b (speed E v) x) ∧
        ∀ i, ‖((dQ (Q.col i):ℂ) - Complex.I*(dQ (J x (Q.col i)):ℂ))/(Real.sqrt 2:ℂ)‖^2 ≤
          16 * P * R i := by
  obtain ⟨C,hC,h⟩ := gradient_inequality hd hJ hw hg
  refine ⟨C,hC,?_⟩
  intro P t f v w x hP ht hf hw' hv hdu
  obtain ⟨Q,hQ,hQ'⟩ := h P t f v w x hP ht hf hw' hv hdu
  refine ⟨Q,?_⟩
  intro ι _ e
  dsimp only
  simp_rw [← Q.column_square e,complex_column_square]
  exact ⟨hQ,hQ'⟩

end MAKH.AB
