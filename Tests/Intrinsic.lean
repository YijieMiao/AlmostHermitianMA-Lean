module

import MAKH

open MAKH.Intrinsic
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} (J : E →L[ℝ] E)
  (hJJ : ∀ x, J (J x) = -x) (horth : ∀ x, ‖J x‖ = ‖x‖)

include hJJ horth in
example (hd : Module.finrank ℝ E = 2 * n) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E, ∀ i, b (.inr i) = J (b (.inl i)) :=
  exists_adapted J hJJ horth hd

include hJJ in
example (b c : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) (hc : ∀ i, c (.inr i) = J (c (.inl i))) :
    b.toBasis.det c = 1 :=
  adapted_det J hJJ b c hb hc

include hJJ in
example (b c : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) (hc : ∀ i, c (.inr i) = J (c (.inl i))) :
    b.toBasis.det = c.toBasis.det :=
  adapted_volumeForm J hJJ b c hb hc

open MeasureTheory Module

include hJJ horth in
example [MeasurableSpace E] [BorelSpace E] (hd : Module.finrank ℝ E = 2 * n) :
    ∃ b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E, (∀ i, b (.inr i) = J (b (.inl i))) ∧
      volume (parallelepiped b) = 1 ∧ MeasurePreserving b.repr volume volume :=
  exists_adapted_volume J hJJ horth hd

include hJJ horth in
example (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (hb : ∀ i, b (.inr i) = J (b (.inl i))) (X Y : E) :
    ⟪J X, Y⟫ = ∑ i : Fin n,
      (b.toBasis.dualBasis (.inl i) X * b.toBasis.dualBasis (.inr i) Y -
       b.toBasis.dualBasis (.inr i) X * b.toBasis.dualBasis (.inl i) Y) :=
  fundamental_coordinates J hJJ horth b hb X Y
