module

import MAKH

open MAKH MAKH.Frozen MAKH.Perron Metric Set Matrix

variable {V d : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Fintype d] [DecidableEq d] [Nonempty d]
    {G : Matrix d d ℝ → ℝ} {l L τ ν : ℝ} {u v g q : V → ℝ} {x : V}

example {δ : ℝ} (hδ : 0 < δ) :
    u x ≤ blend δ u v x ∧ v x - δ ≤ blend δ u v x ∧ blend δ u v x ≤ max (u x) (v x) :=
  blend_bounds hδ u v x

example {δ : ℝ} (e : d → V) (hl : 0 < l) (hG : UnitOperator l L G) (hδ : 0 < δ)
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (hs : 0 ≤ G (hessian e u x)) (ht : 0 ≤ G (hessian e v x)) :
    ContDiffAt ℝ 2 (blend δ u v) x ∧ 0 ≤ G (hessian e (blend δ u v) x) :=
  ⟨blend_smooth δ hu hv,
   blend_subsolution e hl (fun P N h ↦ (hG.2.2.2 P N h).1) hG.2.2.1 hδ hu hv hs ht⟩
