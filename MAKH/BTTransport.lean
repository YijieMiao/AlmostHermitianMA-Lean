module

public import MAKH.BTVariableFrame
public import MAKH.LeviTransition

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

variable {I : E →L[ℝ] E} {T : E → E} {x : E} {ψ P : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Transport of a smooth potential with a pluriharmonic change of gauge. -/
theorem transport_hessian
    (hT : ContDiffAt ℝ 2 T x)
    (hC : ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ContDiffAt ℝ 2 ψ (T x)) (hP : ContDiffAt ℝ 2 P x)
    (he : ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (hu : ContDiffAt ℝ 2 u (T x)) (X Y : E) :
    Chart.complexHessian (fun _ => I) (fun y => u (T y) - (ψ (T y) - P y)) x X Y =
      Chart.complexHessian (fun _ => J) u (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y) := by
  have hc : ContDiffAt ℝ 2 (ψ ∘ T) x := hψ.comp x hT
  have hf : ContDiffAt ℝ 2 (u ∘ T) x := hu.comp x hT
  change Chart.complexHessian (fun _ => I) (fun y => (u ∘ T) y - ((ψ ∘ T) y - P y)) x X Y = _
  rw [Chart.complexHessian_sub hf (hc.sub hP) (differentiableAt_const I),
    Chart.complexHessian_sub hc hP (differentiableAt_const I),
    Chart.complexHessian_transition (J := fun _ => I) (K := fun _ => J) hT hu
      (differentiableAt_const J) hC,
    Chart.complexHessian_transition (J := fun _ => I) (K := fun _ => J) hT hψ
      (differentiableAt_const J) hC,
    he,sub_self,sub_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem density_pullback
    (hC : ∀ Y, fderiv ℝ T x (I Y) = J (fderiv ℝ T x Y))
    (he : ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (b : Fin n → E) :
    density I b P x = density J (fun i => fderiv ℝ T x (b i)) ψ (T x) := by
  simp only [density,matrix,he,hC]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Transport of an entire decreasing regularization to a smaller
ball, including the exact density formula in the moving frame. -/
theorem transport_decreases {w : ℕ → E → ℝ} {p : E}
    (hJ : ∀ X, J (J X) = -X) (hI : ∀ X, I (I X) = -X)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hC : ∀ x ∈ closedBall p r, ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ∀ y ∈ ball z R, ContDiffAt ℝ ∞ ψ y)
    (hP : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall p r, ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (hw : DecreasesTo J z R (u+ψ) w)
    (hu : ∃ B : ℝ, ∀ y ∈ closedBall z R, |(u+ψ) y| ≤ B) :
    ∃ b : ℕ → E → ℝ, DecreasesTo I p r (u ∘ T + P) b ∧
      (∃ B : ℝ, ∀ j, ∀ x ∈ closedBall p r, |b j x| ≤ B) ∧
      ∀ j, ∀ x ∈ closedBall p r, ∀ a : Fin n → E, density I a (b j) x =
        density J (fun i => fderiv ℝ T x (a i)) (w j) (T x) := by
  let K := closedBall p r
  let b (j : ℕ) (x : E) := w j (T x) - (ψ (T x) - P x)
  have hm (x : E) (hx : x ∈ K) := ball_subset_closedBall (hM hx)
  have hb (j : ℕ) (x : E) (hx : x ∈ K) : ContDiffAt ℝ ∞ (b j) x :=
    ((hw.1 j (T x) (hm x hx)).1.comp x (hT x hx)).sub
      (((hψ _ (hM hx)).comp x (hT x hx)).sub (hP x hx))
  have hh (j : ℕ) (x : E) (hx : x ∈ K) (X Y : E) :
      Chart.complexHessian (fun _ => I) (b j) x X Y =
        Chart.complexHessian (fun _ => J) (w j) (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y) :=
    transport_hessian ((hT x hx).of_le (by simp)) (hC x hx)
      ((hψ _ (hM hx)).of_le (by simp)) ((hP x hx).of_le (by simp)) (he x hx)
      ((hw.1 j (T x) (hm x hx)).1.of_le (by simp)) X Y
  refine ⟨b,⟨?_,?_,?_⟩,?_,fun j x hx => density_pullback (hC x hx).self_of_nhds (hh j x hx)⟩
  · intro j x hx
    refine ⟨hb j x hx,fun X => ?_⟩
    rw [← levi_constant ((hb j x hx).of_le (by simp)) hI,hh j x hx,
      (hC x hx).self_of_nhds X,
      levi_constant ((hw.1 j (T x) (hm x hx)).1.of_le (by simp)) hJ]
    exact (hw.1 j (T x) (hm x hx)).2 _
  · intro x hx j k hjk
    exact sub_le_sub_right (hw.2.1 _ (hm x hx) hjk) _
  · intro x hx
    have ht := (hw.2.2 _ (hm x hx)).sub_const (ψ (T x) - P x)
    have ht' : (u+ψ) (T x) - (ψ (T x) - P x) = (u ∘ T + P) x := by
      simp only [Pi.add_apply,Function.comp_apply]
      ring
    rw [ht'] at ht
    exact ht
  · obtain ⟨B,hB⟩ := hw.uniform_bound hu
    have hc : ContinuousOn (fun x => ψ (T x) - P x) K :=
      fun x hx => (((hψ _ (hM hx)).comp x (hT x hx)).sub (hP x hx)).continuousAt.continuousWithinAt
    obtain ⟨C,hD⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn hc
    exact ⟨B+C,fun j x hx => (abs_sub _ _).trans
      (add_le_add (hB j _ (hm x hx)) (by simpa using hD x hx))⟩

end MAKH.BT
