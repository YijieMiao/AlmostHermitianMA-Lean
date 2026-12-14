module
public import MAKH.ViscEK

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix
namespace MAKH.Frozen
open MAKH.Perron
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {l L : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- Classical solvability and uniqueness on the closed ball. Functions
outside the ball are deliberately not compared. Only the restriction of
the datum to the sphere enters either the hypotheses or the estimate. -/
theorem sphere_ek (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧
    ∀ G : Matrix d d ℝ → ℝ, UnitOperator l L G →
    ∀ w : E → ℝ, ContinuousOn w (sphere 0 1) →
    ∃ u : E → ℝ, ContinuousOn u (closedBall 0 1) ∧ (∀ y, ‖y‖ = 1 → w y = u y) ∧
      (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) ∧
      (∀ v : E → ℝ, ContinuousOn v (closedBall 0 1) → IsSubsolution e G v →
        IsSupersolution e G v → (∀ y, ‖y‖ = 1 → w y = v y) → EqOn v u (closedBall 0 1)) ∧
      ∀ a : ℝ, 0 ≤ a → (∀ y, ‖y‖ = 1 → |w y| ≤ a) →
        (∀ y ∈ closedBall (0:E) 1, |u y| ≤ a) ∧
        ∀ y ∈ ball (0:E) (1/2), |u y| ≤ D*a ∧ ‖fderiv ℝ u y‖ ≤ D*a ∧
          ‖Jet.d2 u y‖ ≤ D*a ∧ ∀ z ∈ ball (0:E) (1/2),
          ‖Jet.d2 u y - Jet.d2 u z‖ ≤ D*a * ‖y-z‖^ν := by
  obtain ⟨D,ν,hD,hν,h⟩ := classical_ek_full (d:=d) hl hL
  refine ⟨D,ν,hD,hν,?_⟩
  intro G hG w hw
  obtain ⟨u,hc,hb,he⟩ := continuous_boundary hl hL G hG w hw
  obtain ⟨_,hs,ht⟩ := viscosity_of_classical hl hG he
  refine ⟨u,hc,hb,he,?_,?_⟩
  · intro v hv hv₁ hv₂ hb' x hx
    have H : ∀ y, ‖y‖ = 1 → v y = u y := fun y hy => (hb' y hy).symm.trans (hb y hy)
    exact le_antisymm
      (sub_nonpos.mp (ViscInterior.comparison e hl hL hG hv hv₁ hc ht
        (fun z hz => sub_nonpos.mpr (H z hz).le) x hx))
      (sub_nonpos.mp (ViscInterior.comparison e hl hL hG hc hs hv hv₂
        (fun z hz => sub_nonpos.mpr (H z hz).ge) x hx))
  · intro a ha hw'
    have hz : ∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 (fun _ => (0:ℝ)) x ∧
        G (hessian e (fun _ => (0:ℝ)) x) = 0 := by
      intro x _
      refine ⟨contDiffAt_const,?_⟩
      rw [show hessian e (fun _ => (0:ℝ)) x = 0 by ext;simp [hessian],hG.1]
    obtain ⟨_,hz₁,hz₂⟩ := viscosity_of_classical hl hG hz
    have H (z : E) (h : ‖z‖ = 1) : -a ≤ u z ∧ u z ≤ a := by
      rw [← hb z h]
      exact abs_le.mp (hw' z h)
    have hh (x) (hx : x ∈ closedBall (0:E) 1) : |u x| ≤ a := by
      have h₁ := ViscInterior.comparison e hl hL hG hc hs continuousOn_const hz₂
        (b:=a) (fun z h => by simpa using (H z h).2) x hx
      have h₂ := ViscInterior.comparison e hl hL hG continuousOn_const hz₁ hc ht
        (b:=a) (fun z h => by simpa using neg_le.mp (H z h).1) x hx
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨hh,h G hG u a ha hh he⟩

end MAKH.Frozen
