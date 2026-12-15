module
public import DiniEndpoint.ABAUXClosed
public import DiniEndpoint.ABScaleFacts

/-!
# Smooth auxiliary potentials on the compact manifold

The residual is written in exterior powers relative to the original
background. No additive normalization is imposed on the auxiliary potential.
-/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology
open scoped Manifold ContDiff
namespace MAKH.AB.Auxiliary
open AH CTW Chart Intrinsic TwoPoint

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {s t : ℝ}
  {F G u v w : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

def LogVolume (n : ℕ) (hw : IsPositiveForm J ωg) (v R : M → ℝ) : Prop :=
  ContMDiff I₀ 𝓘(ℝ) ∞ v ∧
  (∀ p X, X ≠ 0 → 0 < potentialForm v (inFrame J) (atCenter ωg) p X
     (inFrame J p (chartAt E p p) X)) ∧
  ∀ p, realWedge (potentialForm v (inFrame J) (atCenter ωg) p)
      (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
    Real.exp (R p) • realWedge (atCenter ωg p) (center_skew hw p) ^ n

variable {hw : IsPositiveForm J ωg}

omit [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M] [ConnectedSpace M] in
/-- Convert the equation with the second background into the log-volume
identity used as the initial value of the resolvent. -/
theorem initial_volume {hχ : IsPositiveForm J χ} {b : ℝ}
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hs : solution n hw hχ u F b)
    (hG : ∀ p, realWedge (atCenter ωg p) (center_skew hw p) ^ n =
      Real.exp (G p) • realWedge (atCenter χ p) (center_skew hχ p) ^ n) :
    LogVolume n hw u (fun x => F x+b-G x) := by
  refine ⟨hu,hs.2.2.1,fun p => ?_⟩
  rw [hs.2.2.2 p,hG p,smul_smul,← Real.exp_add,sub_add_cancel]

theorem normalize (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : LogVolume n hw u F) :
    ∃ c : ℝ, solution n hw hw (fun p => u p-c) F 0 := by
  obtain ⟨c,_,hc⟩ := normalize_equation_two hd hJ hw hw (hu.1.of_le (by simp))
    (F:=F) (b:=0) (fun p => by simpa using hu.2.2 p)
  exact ⟨c,hc⟩

/-- The contact order follows from the center-chart matrix comparison,
including the first-order drift for non-integrable J. -/
theorem contact (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hv : LogVolume n hw v G) (hu : LogVolume n hw u F) :
    ∃ x, (∀ y, v y-u y ≤ v x-u x) ∧ G x ≤ F x := by
  obtain ⟨b,hb⟩ := normalize hd hJ hv
  obtain ⟨c,hc⟩ := normalize hd hJ hu
  obtain ⟨_,_,_,_,h⟩ := common_frames hd hJ hw hw
  obtain ⟨_,hA⟩ := h _ _ _ hb
  obtain ⟨_,hB⟩ := h _ _ _ hc
  obtain ⟨x,hx,_,hh⟩ := density_comparison (frame_differentiable hJ)
    (fun p => frame_square hJ p (mem_extChartAt_target p)) hA hB
  exact ⟨x,fun y => by linarith only [hx y],by simpa using hh⟩

theorem shift_control (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hs : 0 < s)
    (hv : LogVolume n hw v (fun x => G x+s*v x))
    (hu : LogVolume n hw u (fun x => F x+s*u x))
    {B : ℝ} (hb : ∀ x, |G x-F x| ≤ B) (x : M) :
    |v x-u x| ≤ B/s := by
  obtain ⟨p,hp,he⟩ := contact hd hJ hv hu
  obtain ⟨q,hq,he'⟩ := contact hd hJ hu hv
  rw [le_div_iff₀ hs,← abs_of_pos hs,← abs_mul,abs_le]
  exact ⟨by linarith only [he',mul_le_mul_of_nonneg_left (hq x) hs.le,(abs_le.mp (hb q)).2],
    by linarith only [he,mul_le_mul_of_nonneg_left (hp x) hs.le,(abs_le.mp (hb p)).1]⟩

theorem one_step (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (ht : 0 < t)
    (hv : LogVolume n hw v (fun x => G x+(v x-w x)/t))
    (hu : LogVolume n hw u F)
    {A B : ℝ} (hG : ∀ x, |G x-F x| ≤ B) (hw' : ∀ x, |w x-u x| ≤ A) (x : M) :
    |v x-u x| ≤ A+t*B := by
  obtain ⟨p,hp,he⟩ := contact hd hJ hv hu
  obtain ⟨q,hq,he'⟩ := contact hd hJ hu hv
  have h₁ := (div_le_iff₀ ht).mp
    (show (v p-w p)/t ≤ B by linarith only [he,(abs_le.mp (hG p)).1])
  have h₂ := (le_div_iff₀ ht).mp
    (show -B ≤ (v q-w q)/t by linarith only [he',(abs_le.mp (hG q)).2])
  exact abs_le.mpr
    ⟨by linarith only [hq x,h₂,(abs_le.mp (hw' q)).1],
      by linarith only [hp x,h₁,(abs_le.mp (hw' p)).2]⟩

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- The unnormalized equation log det A(v) = F + s v for every positive s. -/
theorem solve (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hs : 0 < s) (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) :
    ∃! v, LogVolume n hw v (fun x => F x+s*v x) := by
  have hcl := Auxiliary.path_closed hd hn hJ hw hg hs hF
  have hop := Auxiliary.path_open hd hn hJ hw hs hF
  have he := IsClopen.eq_univ ⟨hcl,hop⟩ ⟨_,origin hw s F⟩
  have hm : (⟨1,by simp⟩ : Icc (0:ℝ) 1) ∈ parameters n hw s F := he.symm ▸ mem_univ _
  obtain ⟨u,b,hu,hsol⟩ := hm
  let v := fun x => u x-(-b/s)
  have hv : LogVolume n hw v (fun x => F x+s*v x) := by
    refine ⟨hu.sub contMDiff_const,fun p => ?_,fun p => ?_⟩
    · unfold v
      rw [translate_form]
      exact hsol.2.2.1 p
    · have heq : F p+s*v p = F p+s*u p+b := by unfold v; field_simp; ring
      dsimp only
      rw [heq]
      simpa only [v,translate_form,Subtype.coe_mk,one_mul] using hsol.2.2.2 p
  refine ⟨v,hv,fun z hz => funext fun x => ?_⟩
  have hh := shift_control hd hJ hs hz hv (B:=0) (fun _ => by simp) x
  simpa [sub_eq_zero] using hh

/-- Existence and uniqueness at one elliptic step, including the solution
with nonzero previous iterate. -/
theorem resolvent (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (ht : 0 < t) (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F) (hw' : ContMDiff I₀ 𝓘(ℝ) ∞ w) :
    ∃! v, LogVolume n hw v (fun x => F x+(v x-w x)/t) := by
  have hs : ContMDiff I₀ 𝓘(ℝ) ∞ (fun x => F x - t⁻¹*w x) :=
    hF.sub ((contMDiff_const (c:=t⁻¹)).mul hw')
  have heq : ∀ v : M → ℝ, (fun x => F x+(v x-w x)/t) = (fun x => F x-t⁻¹*w x+t⁻¹*v x) :=
    fun v => funext fun x => by rw [div_eq_inv_mul]; ring
  simp_rw [heq]
  exact solve hd hn hJ hw hg (inv_pos.mpr ht) hs

end MAKH.AB.Auxiliary
