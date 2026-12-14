module

public import MAKH.TorusForms
public import MAKH.WedgeInjective

@[expose] public section

/-!
# Coordinate reconstruction on the flat complex torus

These identities apply to all potentials, so the use of a coordinate
exterior expansion in the class quantified over in Corollary 5.2 has
the same meaning as the intrinsic alternating two-form.
-/

namespace MAKH.Flat

open ExteriorAlgebra

variable {n : ℕ}

/-- Reconstruction in the split real coordinate basis. -/
theorem cover_expansion (X : Cover n) :
    (∑ i, ((X i).1 • eX i + (X i).2 • eY i)) = X := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · ext <;> simp [eX, eY, axisX, axisY]
  · intro i _ hij
    simp [eX, eY, hij.symm]
  · simp

private theorem symmetric_sum {f g : Fin n → Fin n → ℝ}
    (h : ∀ i j, f i j + f j i = g i j + g j i) :
    (∑ i, ∑ j, f i j) = ∑ i, ∑ j, g i j := by
  have e : (∑ i, ∑ j, (f i j + f j i)) = ∑ i, ∑ j, (g i j + g j i) := by
    simp_rw [h]
  simp only [Finset.sum_add_distrib] at e
  rw [Finset.sum_comm (f := fun i j ↦ f j i),
    Finset.sum_comm (f := fun i j ↦ g j i)] at e
  linarith only [e]

/-- The coefficient formula represents the original alternating bilinear
form on every pair, including all off-diagonal terms. -/
theorem exterior_eval (A : Cover n →ₗ[ℝ] Cover n →ₗ[ℝ] ℝ)
    (hA : ∀ X Y, A X Y = -A Y X) (X Y : Cover n) :
    wedgeEval ![X,Y] (exterior (fun U V ↦ A U V)) = A X Y := by
  conv => rhs; rw [← cover_expansion X, ← cover_expansion Y]
  simp only [exterior, map_sum, map_add, map_smul, wedgeEval_two, smul_eq_mul,
    LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply symmetric_sum
  intro i j
  have hx (k : Fin n) (U : Cover n) : torusDx k U = (U k).1 := rfl
  have hy (k : Fin n) (U : Cover n) : torusDy k U = (U k).2 := rfl
  simp only [hx, hy]
  rw [hA (eY i) (eX j), hA (eY j) (eX i), hA (eY j) (eY i), hA (eX j) (eX i)]
  ring

theorem exterior_mem (A : Cover n → Cover n → ℝ) :
    exterior A ∈ ⋀[ℝ]^2 (Module.Dual ℝ (Cover n)) := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (wedgePair_mem _ _))
    (Submodule.smul_mem _ _ (wedgePair_mem _ _)))
    (Submodule.smul_mem _ _ (wedgePair_mem _ _))

theorem exterior_canonical (A : Cover n →ₗ[ℝ] Cover n →ₗ[ℝ] ℝ) (hA : ∀ X Y, A X Y = -A Y X) :
    exterior (fun X Y ↦ A X Y) = asRealWedge A hA :=
  ((asRealWedge_eq_iff A hA (exterior_mem _)).mpr (exterior_eval A hA)).symm

/-- The background as a bundled real bilinear map. -/
noncomputable def backgroundBilinear (n : ℕ) : Cover n →ₗ[ℝ] Cover n →ₗ[ℝ] ℝ :=
  ∑ i : Fin n, (2 : ℝ) • ((torusDx i).smulRight (torusDy i) -
    (torusDy i).smulRight (torusDx i))

theorem backgroundBilinear_apply (X Y : Cover n) :
    backgroundBilinear n X Y = background X Y := by
  simp only [backgroundBilinear, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.smulRight_apply, smul_eq_mul, background,
    torusPair, mul_one]
  rfl

theorem background_skew (X Y : Cover n) : background X Y = -background Y X := by
  rw [background, background, torusPair, torusPair, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The deformed form is bilinear for all smooth potentials, independently
of the number of active coordinates. This algebraic assertion also holds
for the totalized derivative at any point. -/
noncomputable def omegaBilinear (u : Torus n → ℝ) (p : Torus n) :
    Cover n →ₗ[ℝ] Cover n →ₗ[ℝ] ℝ :=
  backgroundBilinear n + LinearMap.mk₂ ℝ
    (fun X Y ↦ Chart.complexHessian (fun _ ↦ complexJ n) (inChart u p) 0 X Y)
    (by intros; simp only [Chart.complexHessian, Chart.type11, Chart.ddc, map_add,
      _root_.add_apply]; ring)
    (by intros; simp only [Chart.complexHessian, Chart.type11, Chart.ddc, map_smul,
      _root_.smul_apply, smul_eq_mul]; ring)
    (by intros; simp only [Chart.complexHessian, Chart.type11, Chart.ddc, map_add,
      _root_.add_apply]; ring)
    (by intros; simp only [Chart.complexHessian, Chart.type11, Chart.ddc, map_smul,
      _root_.smul_apply, smul_eq_mul]; ring)

theorem omegaBilinear_apply (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) :
    omegaBilinear u p X Y = omega u p X Y := by
  rw [omegaBilinear, LinearMap.add_apply, LinearMap.add_apply, backgroundBilinear_apply]
  rfl

theorem omegaBilinear_skew (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) :
    omegaBilinear u p X Y = -omegaBilinear u p Y X := by
  rw [omegaBilinear_apply, omegaBilinear_apply, omega, omega, background_skew X Y]
  unfold Chart.complexHessian Chart.type11 Chart.ddc
  ring

/-- In particular, the coordinate assembly in the quantified class in
Corollary 5.2 gives the intrinsic two-form for arbitrary smooth potentials. -/
theorem exterior_omega (u : Torus n → ℝ) (p : Torus n) :
    exterior (omega u p) = asRealWedge (omegaBilinear u p) (omegaBilinear_skew u p) := by
  have h := exterior_canonical (omegaBilinear u p) (omegaBilinear_skew u p)
  simp only [omegaBilinear_apply] at h
  exact h

theorem exterior_omega_eval (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) :
    wedgeEval ![X,Y] (exterior (omega u p)) = omega u p X Y := by
  rw [exterior_omega, asRealWedge_eval, omegaBilinear_apply]

/-- Invariance under the standard complex structure on the product. -/
theorem omega_invariant (u : Torus n → ℝ) (p : Torus n) (X Y : Cover n) :
    omega u p (complexJ n X) (complexJ n Y) = omega u p X Y := by
  have h := Chart.complexHessian_J (J := fun _ ↦ complexJ n) (u := inChart u p)
    (x := 0) complexJ_sq X Y
  rw [omega, omega, h]
  congr 1
  rw [background, background, torusPair, torusPair]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [complexJ_apply, complexJ_apply]; ring

/-- The real metric is 2I. Contracting the two real directions for every
complex index gives twice the complex trace used in the trace threshold. -/
theorem trace_real_contraction (u : Torus n → ℝ) (p : Torus n) :
    2 * trace (omega u p) = ∑ i : Fin n,
      (omega u p (eX i) (complexJ n (eX i)) + omega u p (eY i) (complexJ n (eY i))) / 2 := by
  rw [trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj : complexJ n (eX i) = eY i := by
    funext j
    by_cases h : j = i <;> simp [complexJ_apply, eX, eY, axisX, axisY, h]
  have he := omega_invariant u p (eX i) (complexJ n (eX i))
  rw [hj] at he
  rw [hj, he]
  ring

/-- Pointwise equivalence of the top-power equation in the torus code
with the intrinsic exterior algebra equation for the same bilinear forms. -/
theorem exterior_equation_iff (u : Torus n → ℝ) (p : Torus n) (c : ℝ) :
    exterior (omega u p) ^ n = c • (exterior (background (n := n))) ^ n ↔
      asRealWedge (omegaBilinear u p) (omegaBilinear_skew u p) ^ n =
        c • asRealWedge (backgroundBilinear n) (by
          intro X Y
          rw [backgroundBilinear_apply, backgroundBilinear_apply, background_skew X Y]) ^ n := by
  have hb (X Y : Cover n) : backgroundBilinear n X Y = -backgroundBilinear n Y X := by
    rw [backgroundBilinear_apply, backgroundBilinear_apply, background_skew X Y]
  have h := exterior_canonical (backgroundBilinear n) hb
  simp only [backgroundBilinear_apply] at h
  rw [exterior_omega, h]

end MAKH.Flat
