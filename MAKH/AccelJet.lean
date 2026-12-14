module

public import MAKH.UnitaryConnection

@[expose] public section
noncomputable section
open Set Metric Filter
open scoped ContDiff Topology
namespace MAKH.Accel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem second_chain {f : E → F} {c : ℝ → E} {v a : E}
    (hf : ContDiffAt ℝ ∞ f (c 0))
    (hc : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ c s)
    (hv : HasDerivAt c v 0) (ha : HasDerivAt (deriv c) a 0) :
    HasDerivAt (deriv (f ∘ c))
      (fderiv ℝ (fderiv ℝ f) (c 0) v v + fderiv ℝ f (c 0) a) 0 := by
  have hn : ContDiffAt ℝ 1 (fderiv ℝ f) (c 0) := hf.fderiv_right (by simp)
  have he : deriv (f ∘ c) =ᶠ[𝓝 0] fun s => fderiv ℝ f (c s) (deriv c s) := by
    filter_upwards [hc, hv.continuousAt.eventually ((hf.of_le
      (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp))] with s hs ht
    exact ((ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv
  have hd := ((hn.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hv).clm_apply ha
  rw [hv.deriv] at hd
  exact hd.congr_of_eventuallyEq he

/-- The coordinate first and second derivatives in TM of the moving data
with geodesic centre and radially parallel affine fibre. -/
def first (Γ : E → E →L[ℝ] E →L[ℝ] E) (q v X H : E) : E × E :=
  (X, H - Γ q v X)

def second (Γ : E → E →L[ℝ] E →L[ℝ] E) (q v X H : E) : E × E :=
  (-Γ q X X, -Γ q H X -
    ((fderiv ℝ Γ q X v + Γ q (H - Γ q v X)) X + Γ q v (-Γ q X X)))

/-- Covariant acceleration in chart coordinates. -/
def form (f : E × E → E) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    (z : (E × E) × E × E) : E :=
  let w := first Γ z.1.1 z.1.2 z.2.1 z.2.2
  let a := second Γ z.1.1 z.1.2 z.2.1 z.2.2
  let y := fderiv ℝ f z.1 w
  fderiv ℝ (fderiv ℝ f) z.1 w w + fderiv ℝ f z.1 a + Γ (f z.1) y y

variable {f : E × E → E} {Γ : E → E →L[ℝ] E →L[ℝ] E}

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000 in
theorem form_smooth {z : (E × E) × E × E}
    (hf : ContDiffAt ℝ ∞ f z.1)
    (hg : ContDiffAt ℝ ∞ Γ z.1.1) (hy : ContDiffAt ℝ ∞ Γ (f z.1)) :
    ContDiffAt ℝ ∞ (form f Γ) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) z.1 := hf.fderiv_right (by simp)
  have hdd : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) z.1 := hd.fderiv_right (by simp)
  have hgd := hg.fderiv_right (m:=∞) (by simp)
  have h₁ : ContDiffAt ℝ ∞ (fun z : (E × E) × E × E =>
      first Γ z.1.1 z.1.2 z.2.1 z.2.2) z := by unfold first; fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun z : (E × E) × E × E =>
      second Γ z.1.1 z.1.2 z.2.1 z.2.2) z := by unfold second; simp only [add_apply]; fun_prop
  unfold form
  dsimp only
  fun_prop

theorem form_zero {q : E} (hf : ContDiffAt ℝ ∞ f (q,0))
    (h0 : f (q,0) = q)
    (h1 : ∀ᶠ p in 𝓝 q, ∀ A B : E, fderiv ℝ f (p,0) (A,B) = A+B)
    (h2 : ∀ H : E, fderiv ℝ (fderiv ℝ f) (q,0) (0,H) (0,H) = -Γ q H H)
    (hs : ∀ X H, Γ q X H = Γ q H X) (X H : E) :
    form f Γ ((q,0),X,H) = 0 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) (q,0) := hf.fderiv_right (by simp)
  have hbase (A B : E) : fderiv ℝ (fderiv ℝ f) (q,0) (X,0) (A,B) = 0 := by
    let c := fun t : ℝ => (q + t • X, (0:E))
    have hc : HasDerivAt c (X,0) 0 := by
      unfold c
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const X).const_add q).prodMk
        (hasDerivAt_const (0:ℝ) (0:E))
    have he : c 0 = (q,0) := by simp [c]
    rw [← he] at hd ⊢
    have hh := ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hc).clm_apply
      (hasDerivAt_const (0:ℝ) (A,B))
    have hm : (fun t : ℝ => (fderiv ℝ f ∘ c) t (A,B)) =ᶠ[𝓝 0] fun _ => A+B := by
      have hu : Tendsto (fun s : ℝ => q+s • X) (𝓝 0) (𝓝 q) :=
        by simpa [c] using hc.continuousAt.fst.tendsto
      filter_upwards [hu.eventually h1] with t ht
      exact ht A B
    simpa using hh.unique ((hasDerivAt_const (0:ℝ) (A+B)).congr_of_eventuallyEq hm)
  have hsym := hf.isSymmSndFDerivAt (by simp) (0,H) (X,0)
  have hj : fderiv ℝ (fderiv ℝ f) (q,0) (X,H) (X,H) = -Γ q H H := by
    simp only [show (X,H) = (X,0) + (0,H) by simp, map_add, add_apply, hsym, hbase, h2, add_zero, zero_add]
  simp only [form,first,second,map_zero,zero_apply,sub_zero,hj,
    h1.self_of_nhds,h0,zero_add,add_zero]
  simp only [map_add,add_apply, hs X H]
  abel

end MAKH.Accel
