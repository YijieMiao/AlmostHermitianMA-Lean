module

public import MAKH.CTWRegular

@[expose] public section

/-!
# Smooth canonical image

Test the numerator and denominator against the same tuple of vectors in
one coordinate patch. The denominator stays nonzero there. The numerator
can be singular for some real parameters, so the argument uses a ratio of
polynomials and differentiates at zero without taking a logarithm.
-/

noncomputable section
open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem direction_smooth_at {j : E → E →L[ℝ] E} {u : E → ℝ} {z : E}
    (hj : ContDiffAt ℝ ∞ j z) (hu : ContDiffAt ℝ ∞ u z) (X Y : E) :
    ContDiffAt ℝ ∞ (fun y => direction j u y X Y) z := by
  have hc : ContDiffAt ℝ ∞ (dc j u) z :=
    ((hu.fderiv_right (m := ∞) (by simp)).clm_comp hj).neg
  have hd := hc.fderiv_right (m := ∞) (by simp)
  have hx := hj.clm_apply (contDiffAt_const (c := X))
  have hy := hj.clm_apply (contDiffAt_const (c := Y))
  simp only [direction_apply, complexHessian, type11, ddc]
  exact (((((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const).sub
    ((hd.clm_apply contDiffAt_const).clm_apply contDiffAt_const)).add
      (((hd.clm_apply hx).clm_apply hy).sub ((hd.clm_apply hy).clm_apply hx))).div_const _).div_const _

variable [FiniteDimensional ℝ E] {n : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsManifold 𝓘(ℝ,E) ∞ M] {J : EndField E M} {ωg : TwoField E M}
  {hw : IsPositiveForm J ωg} {η f : M → ℝ} {V : ℝ → M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1100000 in
/-- The genuine volume ratio is jointly smooth in the real parameter and
in every coordinate system on the manifold, including away from the centre. -/
theorem volume_chart_smooth (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ η) (hv : VolumePath n hw η V)
    (p : M) (t : ℝ) {z : E} (hz : z ∈ (extChartAt I₀ p).target) :
    ContDiffAt ℝ ∞ (fun y : ℝ × E => V y.1 ((extChartAt I₀ p).symm y.2)) (t,z) := by
  let c := extChartAt I₀ p
  let j := inFrame J p
  let u := localPotential E η p
  let A := inFrameForm ωg p
  let B (y : ℝ × E) := A y.2 + y.1 • direction j u y.2
  have hb (y : ℝ × E) := line_skew (form_skew hw p y.2) (direction_skew j u y.2) y.1
  have ho : IsOpen c.target := by simpa [c,mfld_simps] using (chartAt E p).open_target
  have hne := realWedge_power_ne_zero hd _ (frame_square hJ p hz) _ (form_skew hw p z)
    (form_type hw p hz) (inFrameForm_positive hw p hz)
  obtain ⟨v,hn⟩ : ∃ v : Fin (2*n) → E,
      wedgeEval v (realWedge (A z) (form_skew hw p z) ^ n) ≠ 0 := by
    by_contra! hall
    exact hne (wedgeEval_ext (wedge_two_pow_mem (asRealWedge_mem _ _) n)
      (Submodule.zero_mem _) (fun v => by rw [map_zero]; exact hall v))
  have he := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) p hz).contMDiffAt
    (by simp [mfld_simps])
  have hu' : ContDiffAt ℝ ∞ u z := ((hu _).comp z he).contDiffAt
  have hj : ContDiffAt ℝ ∞ j z := ho.contDiffOn_iff.mp (hJ.1 p) hz
  have ha (X Y : E) : ContDiffAt ℝ ∞ (fun y : ℝ × E => A y.2 X Y) (t,z) :=
    (((ho.contDiffOn_iff.mp (hw.1 p) hz).clm_apply (contDiffAt_const (c := X))).clm_apply
      (contDiffAt_const (c := Y))).comp (t,z) contDiffAt_snd
  have hB (X Y : E) : ContDiffAt ℝ ∞ (fun y => B y X Y) (t,z) := by
    change ContDiffAt ℝ ∞ (fun y : ℝ × E => A y.2 X Y + y.1 * direction j u y.2 X Y) (t,z)
    have hs : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E → E) (t,z) := contDiffAt_snd
    have hg := (direction_smooth_at hj hu' X Y).comp (t,z) hs
    exact (ha X Y).add (contDiffAt_fst.mul hg)
  have hD := contDiffAt_wedge_power (fun y : ℝ × E => A y.2) (fun y => form_skew hw p y.2)
    ha n (wedgeEval v)
  have hN := contDiffAt_wedge_power B hb hB n (wedgeEval v)
  apply (hN.div hD hn).congr_of_eventuallyEq
  have hts : ∀ᶠ y : ℝ × E in 𝓝 (t,z), y.2 ∈ c.target :=
    continuousAt_snd.preimage_mem_nhds (ho.mem_nhds hz)
  filter_upwards [hts,hD.continuousAt.eventually_ne hn] with y hy hy'
  apply (eq_div_iff hy').mpr
  have hEq : realWedge (B y) (hb y) ^ n =
      V y.1 (c.symm y.2) • realWedge (A y.2) (form_skew hw p y.2) ^ n :=
    volumePath_chart hJ (hu.of_le (by simp)) hv p hy y.1
  dsimp only
  rw [hEq,map_smul,smul_eq_mul]

/-- The canonical derivative of a smooth potential is a smooth function.
On each chart it is the partial time derivative of the volume ratio at zero. -/
theorem canonical_smooth (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ η) (hc : Canonical n hw η f) :
    ContMDiff I₀ 𝓘(ℝ) ∞ f := by
  obtain ⟨W,hW⟩ := (exists_unique_volumePath hd hJ hw η).exists
  intro p
  let c := extChartAt I₀ p
  let z := c p
  let F := fun y : ℝ × E => W y.1 (c.symm y.2)
  have hz : z ∈ c.target := mem_extChartAt_target p
  have ho : IsOpen c.target := by simpa [c,mfld_simps] using (chartAt E p).open_target
  have hr (x : E) (hx : x ∈ c.target) : ContDiffAt ℝ ∞ F (0,x) :=
    volume_chart_smooth hd hJ hu hW p 0 hx
  have hs : ContDiffAt ℝ ∞ (fun y => ((0:ℝ),y)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have ht := ((hr z hz).fderiv_right (m := ∞) (by simp)).comp z hs
  have hl := ht.clm_apply (contDiffAt_const (c := ((1:ℝ),(0:E))))
  rw [contMDiffAt_iff_source,show range I₀ = univ by simp,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  apply hl.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz] with x hx
  have hγ : HasDerivAt (fun t => (t,x)) (1,0) (0:ℝ) :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have ha := ((hr x hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hγ
  exact (volumePath_deriv hd hJ hW hc (c.symm x)).unique ha

/-- Every smooth test potential has a smooth representative for the
canonical operator. No compactness or measure is needed. -/
theorem smooth_canonical (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (v : C^∞⟮I₀,M; ℝ⟯) :
    ∃ g : C(M,ℝ), Canonical n hw v g ∧ ContMDiff I₀ 𝓘(ℝ) ∞ g := by
  obtain ⟨g,hg⟩ := (exists_unique_canonical hd hJ hw v).exists
  have hs := canonical_smooth hd hJ v.contMDiff hg
  exact ⟨⟨g,hs.continuous⟩,hg,hs⟩

end MAKH.CTW
