module

public import MAKH.EKNet
public import MAKH.EKWeight
public import MAKH.EKOsc
public import MAKH.EKGood

@[expose] public section
noncomputable section

open Matrix Set Metric
namespace MAKH.Frozen
variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- Classical constant-coefficient interior estimate needed by the
frozen iteration in MA §4. The exponent and the bound are fixed before
the operator and solution. No differentiability of the operator, no
derivatives above order two and no a priori Hessian bound are needed. -/
theorem classical_ek {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ D ν : ℝ, 0 < D ∧ 0 < ν ∧ EKOnUnit e l L D ν := by
  obtain ⟨N,v,A,hN,hA,hv,hn⟩ := finite_directions (d:=d) hl hL
  obtain ⟨C,hC,hg⟩ := directional_good_point (d:=d) hl hL hN
  obtain ⟨D,ν,hD,hν,hp⟩ := oscillation_power E (E →L[ℝ] E →L[ℝ] ℝ) (Fin N) hA hC
  obtain ⟨D',hd,hw⟩ := ek_weighted (d:=d) hD hν
  refine ⟨D',ν,hd,hν,?_⟩
  intro G hG u hb hu
  let g := fun i x => Jet.d2 u x (v i) (v i)
  have ht (H : E →L[ℝ] E →L[ℝ] ℝ) (i : Fin N) : |H (v i) (v i)| ≤ ‖H‖ := by
    simpa only [Real.norm_eq_abs,hv,mul_one] using H.le_opNorm₂ (v i) (v i)
  apply hw hb (fun x hx => (hu x hx).1)
  have hc : ∀ i, ContinuousOn (g i) (ball (0:E) 1) := by
    intro i z hz
    have h : ContinuousAt (Jet.d2 u) z :=
      (((hu z hz).1.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
        (by simp)).continuousAt
    exact ((h.clm_apply continuousAt_const).clm_apply continuousAt_const).continuousWithinAt
  have hdiff : ∀ i y, y ∈ ball (0:E) 1 → ∀ z ∈ ball (0:E) 1,
      g i y - g i z ≤ ‖Jet.d2 u y - Jet.d2 u z‖ := by
    intro i y _ z _
    exact (le_abs_self _).trans (ht (Jet.d2 u y - Jet.d2 u z) i)
  intro x R M hR hM hi hm
  apply hp g (Jet.d2 u) hc hdiff (hn hG hu) (hg hG hu v hv) x R M hR hM hi hm
  exact fun i y hy => (ht (Jet.d2 u y) i).trans (hm y hy)

end MAKH.Frozen
