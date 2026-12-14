module
public import MAKH.AccelPair
public import MAKH.OrbitDriftBound
public import MAKH.OrbitAbsorption

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000
open MAKH.Riemannian MAKH.AH MeasureTheory MAKH.Profile
open scoped RealInnerProductSpace
open MAKH.Paired (law_int ae_segment)
local notation "S₀" => MAKH.Paired.segment

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MAKH.Paired (matVal)
open MAKH.OrbitCenter (base)
variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

include E in
/-- Four equal pieces of a minimizing geodesic give the scale Ω(r)
when distances up to 4r occur. No doubling of Ω is required. -/
theorem quarter_modulus :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {F : M → ℝ} {Ω : ℝ → ℝ} {R r : ℝ},
      IsDataModulus F Ω R → 0 < r → r < ρ → 4*r ≤ R →
      IsDataModulus F (fun t => 4*Ω (t/4)) (4*r) := by
  obtain ⟨δ,hδ,hn,_⟩ := exists_pos_contMDiffAt_riemannianExp_smul_riemannianLog (I:=I₀) (M:=M)
  refine ⟨δ/4,by positivity,?_⟩
  intro F Ω R r hf hr hr' hR
  obtain ⟨_,h₁,hnn,hmo,hzero,hlim,hmod⟩ := hf
  have ht (t) (ht : t ∈ Icc 0 (4*r)) : t/4 ∈ Icc 0 R :=
    ⟨div_nonneg ht.1 (by norm_num),by linarith only [ht.2,hR,hr]⟩
  refine ⟨by positivity,hR.trans h₁,fun t h => mul_nonneg (by norm_num) (hnn _ (ht t h)),
    fun s hs t ht' hst => mul_le_mul_of_nonneg_left (hmo (ht s hs) (ht t ht')
      (div_le_div_of_nonneg_right hst (by norm_num))) (by norm_num),by simp [hzero],?_,?_⟩
  · have hh : Tendsto (fun t : ℝ => t/4) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,Eventually.mono self_mem_nhdsWithin (fun t ht' => div_pos (show 0 < t from ht') (by norm_num))⟩
      simpa using ((continuousAt_id (x:=(0:ℝ))).div_const 4).continuousWithinAt (s:=Ioi 0) |>.tendsto
    simpa using (tendsto_const_nhds (x:=(4:ℝ))).mul (hlim.comp hh)
  intro x y hxy
  have he : dist x y < δ := by linarith only [hxy,hr']
  let g := GeoPath.segment I₀ δ x y
  have hg : LipschitzOnWith ‖riemannianLog I₀ M x (ball 0 δ) y‖₊ g (Icc 0 1) :=
    lipschitzOnWith_maximalGeodesic.mono (short_interval hn he)
  have hs (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht' : t ∈ Icc (0:ℝ) 1)
      (hu : |s-t| = 1/4) : |F (g s)-F (g t)| ≤ Ω (dist x y/4) := by
    have hb := hg.dist_le_mul s hs t ht'
    rw [coe_nnNorm,log_dist hn he,Real.dist_eq,hu,mul_one_div] at hb
    have hl := ht _ ⟨dist_nonneg,hxy⟩
    have hle := hb.trans hl.2
    exact (hmod _ _ hle).trans (hmo ⟨dist_nonneg,hle⟩ hl hb)
  have ha := hs 0 (1/4) (by norm_num) (by norm_num) (by norm_num)
  have hb := hs (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have hc := hs (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num)
  have hd := hs (3/4) 1 (by norm_num) (by norm_num) (by norm_num)
  have h₀ : g 0 = x := (starts_ends hn he).1
  have h₄ : g 1 = y := (starts_ends hn he).2
  rw [h₀] at ha
  rw [h₄] at hd
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1,(abs_le.mp hb).1,
    (abs_le.mp hc).1,(abs_le.mp hd).1],by linarith only [(abs_le.mp ha).2,
    (abs_le.mp hb).2,(abs_le.mp hc).2,(abs_le.mp hd).2]⟩

end MAKH.Accel
