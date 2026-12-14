module

public import MAKH.OrbitTransportODE
public import MAKH.IntrinsicVariation

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped RealInnerProductSpace
namespace MAKH.Orbit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem cont_inner_map {Z : Type*} [TopologicalSpace Z] {s : Set Z} {A : Z → E →L[ℝ] E}
    (h : ∀ X Y, ContinuousOn (fun z => ⟪A z X,Y⟫) s) : ContinuousOn A s := by
  apply continuousOn_clm_apply.mpr
  intro X
  let e := stdOrthonormalBasis ℝ E
  have he (i) : ContinuousOn (fun z => ⟪e i,A z X⟫ • e i) s := by
    rw [show (fun z => ⟪e i,A z X⟫ • e i) = (fun z => ⟪A z X,e i⟫ • e i) from
      funext fun z => by rw [real_inner_comm]]
    exact (h X (e i)).smul continuousOn_const
  have hc : ContinuousOn (fun z => ∑ i, ⟪e i,A z X⟫ • e i) s :=
    continuousOn_finsetSum _ (fun i _ => he i)
  exact hc.congr (fun z _ => (e.sum_repr' (A z X)).symm)

/-- Solve the continuous parameter problem for the unitary correction by
applying the linear estimate separately to each column. -/
theorem unitary_cont {s : Set ℝ} (hs : IsCompact s)
    {A D U : ℝ → ℝ → E →L[ℝ] E}
    (hA : ContinuousOn (fun z : ℝ × ℝ => A z.1 z.2) (s ×ˢ Icc 0 1))
    (hD : ContinuousOn (fun z : ℝ × ℝ => D z.1 z.2) (s ×ˢ Icc 0 1))
    (hU : ∀ z ∈ s, ∀ t ∈ Icc (0:ℝ) 1,
      HasDerivWithinAt (U z) ((Transport.generator (A z t) (D z t)).comp (U z t)) (Icc 0 1) t)
    (h0 : ∀ z ∈ s, U z 0 = ContinuousLinearMap.id ℝ E) :
    ContinuousOn (fun z : ℝ × ℝ => U z.1 z.2) (s ×ˢ Icc 0 1) := by
  let G := fun z t => Transport.generator (A z t) (D z t)
  have hG : ContinuousOn (fun z : ℝ × ℝ => G z.1 z.2) (s ×ˢ Icc 0 1) :=
    (continuousOn_const (c:=(-1/2:ℝ))).smul (hD.clm_comp hA)
  apply continuousOn_clm_apply.mpr
  intro X
  apply family_ode hs (A:=G) (Y:=fun z t => U z t X) hG
  · intro z hz t ht
    simpa only [ContinuousLinearMap.comp_apply,map_zero,zero_add,add_zero] using!
      (hU z hz t ht).clm_apply (hasDerivWithinAt_const t (Icc 0 1) X)
  · intro z hz w hw
    rw [h0 z hz,h0 w hw]

end MAKH.Orbit

