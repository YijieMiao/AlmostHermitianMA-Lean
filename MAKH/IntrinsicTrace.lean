module

public import MAKH.Intrinsic

@[expose] public section

/-!
# The form of a potential and its trace

At a point in the given real inner product space, J varies in a neighbourhood.
The form below is bundled as a genuine bilinear map. The trace calculation
uses an adapted orthonormal frame whose existence is proved from J.
-/

noncomputable section

namespace MAKH.Intrinsic

open MAKH.Chart ContinuousLinearMap
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {J : V → V →L[ℝ] V} {u : V → ℝ} {x : V}

/-- The chart formula for the perturbed real form ω + ½(ddᶜu)¹˒¹. -/
def deformedForm (J : V → V →L[ℝ] V) (u : V → ℝ) (x : V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  let D := fderiv ℝ (dc J u) x
  let A := D - D.flip
  let B := ((compL ℝ V V ℝ).flip (J x)).comp (A.comp (J x))
  fundamental (J x) + (4 : ℝ)⁻¹ • (A + B)

theorem deformedForm_apply (J : V → V →L[ℝ] V) (u : V → ℝ) (x X Y : V) :
    deformedForm J u x X Y = ⟪J x X, Y⟫ + complexHessian J u x X Y := by
  change ⟪J x X, Y⟫ + (4 : ℝ)⁻¹ * (ddc J u x X Y + ddc J u x (J x X) (J x Y)) = _
  rw [complexHessian, type11]
  ring

theorem deformedForm_skew (hJJ : ∀ X, J x (J x X) = -X)
    (ho : ∀ X, ‖J x X‖ = ‖X‖) (X Y : V) :
    deformedForm J u x X Y = -deformedForm J u x Y X := by
  have hsk : ⟪J x X, Y⟫ = -⟪J x Y, X⟫ := fundamental_skew (J x) hJJ ho X Y
  rw [deformedForm_apply, deformedForm_apply, hsk]
  unfold complexHessian type11 ddc
  ring

theorem deformedForm_J (hJJ : ∀ X, J x (J x X) = -X)
    (ho : ∀ X, ‖J x X‖ = ‖X‖) (X Y : V) :
    deformedForm J u x (J x X) (J x Y) = deformedForm J u x X Y := by
  rw [deformedForm_apply, deformedForm_apply, inner_J_J (J x) ho, complexHessian_J hJJ]

theorem deformedForm_projection {Γ : V →L[ℝ] V →L[ℝ] V} (hΓ : ∀ X Y, Γ X Y = Γ Y X)
    (hJJ : ∀ X, J x (J x X) = -X) (ho : ∀ X, ‖J x X‖ = ‖X‖)
    (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x) (X : V) :
    2 * deformedForm J u x X (J x X) =
      2 * ‖X‖ ^ 2 + realHessian Γ u x X X + realHessian Γ u x (J x X) (J x X) +
        fderiv ℝ u x (drift Γ J x X) := by
  rw [deformedForm_apply, inner_J_J (J x) ho, real_inner_self_eq_norm_sq, mul_add,
    complexHessian_diag hJJ, ddc_diag hΓ hJJ hu hJ]
  ring

variable {n : ℕ} {Γ : V →L[ℝ] V →L[ℝ] V}

/-- Intrinsic complex trace for a two-form defined using a real orthonormal basis. -/
def complexTrace [FiniteDimensional ℝ V] (j : V →L[ℝ] V) (A : V →L[ℝ] V →L[ℝ] ℝ) : ℝ :=
  let b := stdOrthonormalBasis ℝ V
  (∑ i, A (b i) (j (b i))) / 2

theorem complexTrace_real [FiniteDimensional ℝ V] (j : V →L[ℝ] V)
    (A : V →L[ℝ] V →L[ℝ] ℝ) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    complexTrace j A = (∑ i, A (b i) (j (b i))) / 2 := by
  let T := ((compL ℝ V V ℝ).flip j).comp A
  exact congrArg (fun t : ℝ ↦ t / 2) (trace_bilinear T (stdOrthonormalBasis ℝ V) b)

theorem complexTrace_adapted [FiniteDimensional ℝ V] (j : V →L[ℝ] V)
    (A : V →L[ℝ] V →L[ℝ] ℝ) (hA : ∀ X Y, A (j X) (j Y) = A X Y)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V) (he : ∀ i, e (.inr i) = j (e (.inl i))) :
    complexTrace j A = ∑ i, A (e (.inl i)) (j (e (.inl i))) := by
  rw [complexTrace_real j A e, Fintype.sum_sum_type]
  simp_rw [he, hA]
  ring

theorem deformed_trace (hJJ : ∀ X, J x (J x X) = -X) (ho : ∀ X, ‖J x X‖ = ‖X‖)
    (hΓ : ∀ X Y, Γ X Y = Γ Y X) (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V) (he : ∀ i, e (.inr i) = J x (e (.inl i)))
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    (∑ i, deformedForm J u x (e (.inl i)) (J x (e (.inl i)))) =
      n + (∑ i, realHessian Γ u x (b i) (b i)) / 2 +
        fderiv ℝ u x ((4 : ℝ)⁻¹ • ∑ i, drift Γ J x (b i)) := by
  simp_rw [deformedForm_apply, inner_J_J (J x) ho, real_inner_self_eq_norm_sq,
    e.orthonormal.1, one_pow]
  rw [Finset.sum_add_distrib, trace_projection_orthonormal hΓ hJJ hu hJ e he b]
  simp [add_assoc]

theorem exists_deformed_trace [FiniteDimensional ℝ V]
    (hJJ : ∀ X, J x (J x X) = -X) (ho : ∀ X, ‖J x X‖ = ‖X‖)
    (hd : Module.finrank ℝ V = 2 * n)
    (hΓ : ∀ X Y, Γ X Y = Γ Y X) (hu : ContDiffAt ℝ 2 u x) (hJ : DifferentiableAt ℝ J x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    ∃ e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ V, (∀ i, e (.inr i) = J x (e (.inl i))) ∧
      (∑ i, deformedForm J u x (e (.inl i)) (J x (e (.inl i)))) =
        n + (∑ i, realHessian Γ u x (b i) (b i)) / 2 +
          fderiv ℝ u x ((4 : ℝ)⁻¹ • ∑ i, drift Γ J x (b i)) := by
  obtain ⟨e, he⟩ := exists_adapted (J x) hJJ ho hd
  exact ⟨e, he, deformed_trace hJJ ho hΓ hu hJ e he b⟩

end MAKH.Intrinsic
