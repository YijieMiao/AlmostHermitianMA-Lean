module

public import MAKH.BTTransport
public import MAKH.BTJacobian

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}
variable {I : E →L[ℝ] E} {T : OpenPartialHomeomorph E E} {p : E} {ψ P a : E → ℝ}

/-- On an arbitrary interior overlap, transport both the smooth
regularizations and every test function. The frame multiplier and
the real change-of-variables Jacobian are kept separate. -/
theorem overlap_data {w : ℕ → E → ℝ}
    (hJ : ∀ X, J (J X) = -X) (hI : ∀ X, I (I X) = -X) (hv : SpansComplex J v)
    (hK : closedBall p r ⊆ T.source)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ closedBall p r, Function.Injective (fderiv ℝ T x))
    (hC : ∀ x ∈ closedBall p r, ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ∀ y ∈ ball z R, ContDiffAt ℝ ∞ ψ y)
    (hP : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall p r, ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (hw : DecreasesTo J z R (u+ψ) w)
    (hu : ∃ B : ℝ, ∀ y ∈ closedBall z R, |(u+ψ) y| ≤ B) (b : Fin n → E) :
    ∃ l : ℕ → E → ℝ, DecreasesTo I p r (u ∘ T + P) l ∧
      (∃ B : ℝ, ∀ j, ∀ x ∈ closedBall p r, |l j x| ≤ B) ∧
      ∃ c : E → ℝ, ContinuousOn c (closedBall p r) ∧ (∀ x, 0 ≤ c x) ∧
        (∀ x ∈ closedBall p r, density I b P x = c x * density J v ψ (T x)) ∧
        ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball p r →
          ∃ G : E → ℝ, Continuous G ∧ tsupport G ⊆ ball z R ∧ tsupport G ⊆ T '' closedBall p r ∧
            (∀ x ∈ closedBall p r, G (T x) = g x * c x / |(fderiv ℝ T x).det|) ∧
            (∀ j, (∫ y in closedBall z R, G y * density J v (w j) y) =
              ∫ x in closedBall p r, g x * density I b (l j) x) ∧
            ∀ a : E → ℝ, (∫ y in closedBall z R, G y * (a y * density J v ψ y)) =
              ∫ x in closedBall p r, g x * (a (T x) * density I b P x) := by
  obtain ⟨l,hl,hB,hL⟩ := transport_decreases (n := n) hJ hI hM hT hC hψ hP he hw hu
  have hcT : ContinuousOn (fderiv ℝ T) (closedBall p r) := fun x hx =>
    ((hT x hx).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨c,hc,hcp,hce⟩ := hv.continuous_factor hJ (fun x i => fderiv ℝ T x (b i))
    (fun _ => hcT.clm_apply continuousOn_const)
  have hpe (x : E) (hx : x ∈ closedBall p r) :
      density I b P x = c x * density J v ψ (T x) :=
    (density_pullback (hC x hx).self_of_nhds (he x hx) b).trans (hce x ψ (T x))
  refine ⟨l,hl,hB,c,hc,hcp,hpe,fun g hg hs => ?_⟩
  obtain ⟨G,hG,hS,hgi,hg',hchange⟩ := push_test T hK hM hT hi hc hg hs
  refine ⟨G,hG,hS,hgi,hg',fun j => ?_,fun a => ?_⟩
  · rw [hchange]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    dsimp only
    rw [hL j x hx,hce]
  · rw [hchange]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    dsimp only
    rw [hpe x hx,mul_left_comm (c x)]

/-- The relative Monge–Ampère equation is invariant under a holomorphic
change of chart and an arbitrary compatible local potential. Neither
the new frame nor its normalization is prescribed. -/
theorem Approx.overlap
    (hJ : ∀ X, J (J X) = -X) (hI : ∀ X, I (I X) = -X) (hv : SpansComplex J v)
    (hK : closedBall p r ⊆ T.source)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ closedBall p r, Function.Injective (fderiv ℝ T x))
    (hC : ∀ x ∈ closedBall p r, ∀ᶠ t in 𝓝 x, ∀ Y, fderiv ℝ T t (I Y) = J (fderiv ℝ T t Y))
    (hψ : ∀ y ∈ ball z R, ContDiffAt ℝ ∞ ψ y)
    (hP : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ P x)
    (he : ∀ x ∈ closedBall p r, ∀ X Y, Chart.complexHessian (fun _ => I) P x X Y =
      Chart.complexHessian (fun _ => J) ψ (T x) (fderiv ℝ T x X) (fderiv ℝ T x Y))
    (h : Approx J v z R (u+ψ) (fun y => a y * density J v ψ y)) (b : Fin n → E) :
    Approx I b p r (u ∘ T + P) (fun x => a (T x) * density I b P x) := by
  have hu := h.bounded
  obtain ⟨w,_,hw,ha,_,ht,hv'⟩ := h
  obtain ⟨l,hl,⟨B,hB⟩,_,_,_,_,hL⟩ := overlap_data (w := w) hJ hI hv hK hM hT hi hC hψ hP he
    ⟨hw,ha,ht⟩ hu b
  refine ⟨l,B,hl.1,hl.2.1,hB,hl.2.2,fun g hg hs => ?_⟩
  obtain ⟨G,hG,hS,_,_,hj,hg'⟩ := hL g hg hs
  rw [← hg' a]
  exact (hv' G hG hS).congr' (Eventually.of_forall hj)

end MAKH.BT
