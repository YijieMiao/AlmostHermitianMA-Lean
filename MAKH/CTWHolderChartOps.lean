module

public import MAKH.AscoliChart
public import TauCeti.Analysis.Calculus.SecondDerivative
public import TauCeti.Topology.MetricSpace.Holder

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric
open scoped Manifold ContDiff NNReal
namespace MAKH.CTW
open MAKH.AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {α : ℝ≥0}

namespace HolderChart
variable {X Y Z T : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {K : Set X}

theorem smooth (hc : IsCompact K) (hv : Convex ℝ K) (hα : α ≤ 1)
    {A : X → Y} (hA : ∀ x ∈ K, ContDiffAt ℝ 1 A x) :
    ∃ C, HolderOnWith C α A K := by
  have ha : ContDiffOn ℝ 1 A K := fun x hx => (hA x hx).contDiffWithinAt
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn ha.continuousOn
  obtain ⟨N,hN⟩ := ha.exists_lipschitzOnWith (by simp) hv hc
  exact ⟨_,hN.holderOnWith_of_norm_le (f:=A) (M:=M.toNNReal)
    (fun x hx => (hM x hx).trans (Real.le_coe_toNNReal _)) hα⟩

omit [NormedSpace ℝ X] in
theorem pair (hc : IsCompact K) (hα : 0 < α)
    {A : X → Y} {B : X → Z} (F : Y × Z → T)
    (hA : ∃ C, HolderOnWith C α A K) (hB : ∃ C, HolderOnWith C α B K)
    (hF : ContDiff ℝ 1 F) :
    ∃ C, HolderOnWith C α (fun x => F (A x, B x)) K := by
  obtain ⟨M,ha⟩ := hA
  obtain ⟨L,hb⟩ := hB
  let state := fun x => (A x,B x)
  have hs : HolderOnWith (max M L) α state K := by
    apply HolderOnWith.of_dist_le
    intro x hx y hy
    rw [Prod.dist_eq]
    exact max_le ((ha.mono_const (le_max_left _ _)).dist_le hx hy)
      ((hb.mono_const (le_max_right _ _)).dist_le hx hy)
  obtain ⟨Q,hQ⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hc.image_of_continuousOn (hs.continuousOn hα)) hF.locallyLipschitz.locallyLipschitzOn
  have h := hQ.holderOnWith.comp hs (mapsTo_image state K)
  rw [one_mul] at h
  exact ⟨_,h⟩

omit [NormedSpace ℝ X] in
theorem comp (hc : IsCompact K) (hα : 0 < α)
    {A : X → Z →L[ℝ] T} {B : X → Y →L[ℝ] Z}
    (hA : ∃ C, HolderOnWith C α A K) (hB : ∃ C, HolderOnWith C α B K) :
    ∃ C, HolderOnWith C α (fun x => (A x).comp (B x)) K :=
  pair hc hα (fun s => s.1.comp s.2) hA hB (contDiff_fst.clm_comp contDiff_snd)

omit [NormedSpace ℝ X] in
theorem clm {A : X → Y} (L : Y →L[ℝ] Z) (hA : ∃ C, HolderOnWith C α A K) :
    ∃ C, HolderOnWith C α (fun x => L (A x)) K := by
  obtain ⟨C,hC⟩ := hA
  have h := L.lipschitzWith.holderWith.comp_holderOnWith hC
  rw [one_mul] at h
  exact ⟨_,h⟩

omit [NormedSpace ℝ X] in
theorem add (hc : IsCompact K) (hα : 0 < α)
    {A B : X → Y} (hA : ∃ C, HolderOnWith C α A K) (hB : ∃ C, HolderOnWith C α B K) :
    ∃ C, HolderOnWith C α (fun x => A x+B x) K :=
  pair hc hα (fun s => s.1+s.2) hA hB (contDiff_fst.add contDiff_snd)
end HolderChart
end MAKH.CTW
