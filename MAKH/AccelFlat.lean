module
public import MAKH.AccelFlatProjection
public import MAKH.AccelFlatWedge
@[expose] public section
noncomputable section
open Set Matrix
open scoped Manifold ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator Real
namespace MAKH.Flat
variable {n : ℕ}
local notation "Iₙ" => Fin n ⊕ Fin n
local notation "Vₙ" => EuclideanSpace ℝ (Fin n ⊕ Fin n)
local notation "e₀" => EuclideanSpace.basisFun (Fin n ⊕ Fin n) ℝ
set_option maxHeartbeats 1300000

variable (n) in
/-- Corollary 5.2, from the torus top-power equation to the actual
constant projection of a Euclidean Hessian. No restriction is imposed
on which complex or real coordinates the potential depends on. -/
theorem frozen_coordinates :
    ∃ (e : Vₙ ≃L[ℝ] Cover n) (W : Matrix Iₙ (Fin n) ℂ),
      (∀ x i, e x i = (x (.inl i),x (.inr i))) ∧
      Frozen.gram W = (1/2 : ℝ) • 1 ∧ (Frozen.gram W).PosDef ∧
      (Frozen.gram W).map Complex.ofReal ∈ Frozen.window Iₙ (1/2) ∧
      ∀ {φ F : Torus n → ℝ} {b T : ℝ},
        ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ,ℝ) ∞ φ →
        (∀ p, exterior (omega φ p)^n =
          Real.exp (F p+b) • (exterior (background (n:=n)))^n) →
        (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
        (∀ p, trace (omega φ p) ≤ T) →
        ∀ x : Vₙ,
          let A := 1 + Frozen.project W (Frozen.hessian e₀ (φ ∘ project ∘ e) x)
          A.PosDef ∧ A.det.re = Real.exp (F (project (e x))+b) ∧ A.trace.re ≤ T := by
  obtain ⟨hpos,hwin⟩ := splitFrame_window n
  refine ⟨splitCoordinates n,splitFrame n,fun _ _ => rfl,splitFrame_gram n,hpos,hwin,?_⟩
  intro φ F b T hφ he hp ht x A
  have h₂ : ContDiff ℝ 2 (φ ∘ project) := ((smooth_cover φ).mp hφ).of_le (by simp)
  have hu : ContDiff ℝ 2 (φ ∘ project ∘ splitCoordinates n) :=
    h₂.comp (splitCoordinates n).contDiff
  have hs : (Frozen.hessian e₀ (φ ∘ project ∘ splitCoordinates n) x).IsSymm := by
    ext i j
    exact (hu.contDiffAt (x:=x)).isSymmSndFDerivAt (by simp) (e₀ j) (e₀ i)
  have ha : A.IsHermitian := Matrix.isHermitian_one.add (Frozen.project_hermitian _ hs)
  obtain ⟨h₁,h₃,h₄⟩ := split_matrix ha (split_projection h₂ x) (hp _)
    (Real.exp (F (project (splitCoordinates n x))+b))
  exact ⟨h₁,h₃.mp (he _),h₄.trans_le (ht _)⟩

end MAKH.Flat
