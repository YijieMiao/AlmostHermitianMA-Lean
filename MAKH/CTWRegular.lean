module

public import MAKH.CTWVolume
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Joint regularity of the CTW volume line in a fixed C³ direction. -/

noncomputable section

open Bundle Module Filter Set Topology MeasureTheory
open scoped Manifold ContDiff

namespace MAKH.CTW

open Intrinsic Strong Chart AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem direction_regular {J : E → E →L[ℝ] E} {u : E → ℝ}
    {x : E} (hJ : ContDiffAt ℝ 2 J x) (hu : ContDiffAt ℝ 3 u x) (X Y : E) :
    ContDiffAt ℝ 1 (fun y => direction J u y X Y) x := by
  have hc : ContDiffAt ℝ 2 (dc J u) x :=
    ((hu.fderiv_right (m := 2) le_rfl).clm_comp hJ).neg
  have hd := hc.fderiv_right (m := 1) le_rfl
  have hj := hJ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)
  have hx := hj.clm_apply (contDiffAt_const (c := X))
  have hy := hj.clm_apply (contDiffAt_const (c := Y))
  simp only [direction_apply, complexHessian,type11,ddc]
  exact (((((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).add
      (((hd.clm_apply hx).clm_apply hy).sub ((hd.clm_apply hy).clm_apply hx))).div_const _).div_const _

variable [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun (x : M) => TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg} {η f : M → ℝ} {V : ℝ → M → ℝ}

private theorem ratio_regular {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (A B : X → Tensor E)
    (ha : ∀ y u v, A y u v = -A y v u)
    (hb : ∀ y u v, B y u v = -B y v u)
    (hA : ∀ u v, ContDiffAt ℝ 1 (fun y => A y u v) x)
    (hB : ∀ u v, ContDiffAt ℝ 1 (fun y => B y u v) x)
    (hne : realWedge (A x) (ha x) ^ n ≠ 0)
    (q : X → ℝ)
    (h : ∀ᶠ y in 𝓝 x, realWedge (B y) (hb y) ^ n =
      q y • realWedge (A y) (ha y) ^ n) : ContDiffAt ℝ 1 q x := by
  obtain ⟨v,hn⟩ : ∃ v : Fin (2*n) → E,
      wedgeEval v (realWedge (A x) (ha x) ^ n) ≠ 0 := by
    by_contra! hall
    exact hne (wedgeEval_ext (wedge_two_pow_mem (asRealWedge_mem _ _) n)
      (Submodule.zero_mem _) (fun v => by rw [map_zero]; exact hall v))
  have hdc := contDiffAt_wedge_power A ha hA n (wedgeEval v)
  have hbc := contDiffAt_wedge_power B hb hB n (wedgeEval v)
  apply (hbc.div hdc hn).congr_of_eventuallyEq
  filter_upwards [hdc.continuousAt.eventually_ne hn,h] with y hy hy'
  apply (eq_div_iff hy).mpr
  dsimp only
  rw [hy',map_smul,smul_eq_mul]

/-- Control the joint derivative by expressing both actual top forms in
one local coordinate system and testing against the same ordered tuple. -/
theorem volume_chart_regular (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 3 η) (hv : VolumePath n hw η V)
    (p : M) (t : ℝ) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ,E) p).target) :
    ContDiffAt ℝ 1 (fun y : ℝ × E => V y.1 ((extChartAt 𝓘(ℝ,E) p).symm y.2)) (t,z) := by
  let c := extChartAt 𝓘(ℝ,E) p
  let Jp := inFrame J p
  let u := localPotential E η p
  let A := inFrameForm ωg p
  let H := direction Jp u
  have hne : realWedge (A z) (form_skew hw p z) ^ n ≠ 0 :=
    realWedge_power_ne_zero hd _ (frame_square hJ p hz) _ (form_skew hw p z)
      (form_type hw p hz) (inFrameForm_positive hw p hz)
  have ho : IsOpen c.target := by simpa [c,mfld_simps] using (chartAt E p).open_target
  have hA : ContDiffAt ℝ 1 A z := (ho.contDiffOn_iff.mp (hw.1 p) hz).of_le (by simp)
  have hj : ContDiffAt ℝ 2 Jp z := (ho.contDiffOn_iff.mp (hJ.1 p) hz).of_le (by simp)
  have he := (contMDiffWithinAt_extChartAt_symm_range (n := 3) p hz).contMDiffAt
    (by simp [mfld_simps])
  have huc : ContDiffAt ℝ 3 u z := ((hu _).comp z he).contDiffAt
  let B := fun y : ℝ × E => A y.2 + y.1 • H y.2
  have hb (y : ℝ × E) := line_skew (form_skew hw p y.2) (direction_skew Jp u y.2) y.1
  have ha (X Y : E) : ContDiffAt ℝ 1 (fun y : ℝ × E => A y.2 X Y) (t,z) :=
    ((hA.clm_apply (contDiffAt_const (c := X))).clm_apply (contDiffAt_const (c := Y))).comp
      (t,z) contDiffAt_snd
  have hc (X Y : E) : ContDiffAt ℝ 1 (fun y => B y X Y) (t,z) := by
    change ContDiffAt ℝ 1 (fun y : ℝ × E => A y.2 X Y + y.1 * direction Jp u y.2 X Y) (t,z)
    have hds : ContDiffAt ℝ 1 (Prod.snd : ℝ × E → E) (t,z) := contDiffAt_snd
    have hdir := (direction_regular hj huc X Y).comp (t,z) hds
    exact (ha X Y).add (contDiffAt_fst.mul hdir)
  refine ratio_regular (x := (t,z)) (n := n) (fun y => A y.2) B
    (fun y => form_skew hw p y.2) hb ha hc hne _ ?_
  have hts : ∀ᶠ y : ℝ × E in 𝓝 (t,z), y.2 ∈ c.target :=
    continuousAt_snd.preimage_mem_nhds (ho.mem_nhds hz)
  have hu' : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) 2 η := hu.of_le (by norm_num)
  filter_upwards [hts] with y hy
  exact volumePath_chart hJ hu' hv p hy y.1

end MAKH.CTW
