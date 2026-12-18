import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Module.Basic

/-! Rigidity of the first coordinate of the fibre product. Equality here is
almost everywhere, including in the hypothesis for pairs of points. -/
open MeasureTheory Filter
namespace MeasureDifference

variable {Ω T C : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [AddCommGroup T] [AddCommGroup C]

/-- The kernel of the difference operator on a probability space. -/
theorem ae_constant (u : Ω → T)
    (h : ∀ᵐ z ∂μ.prod μ, u z.1 - u z.2 = 0) :
    ∃ a : T, ∀ᵐ t ∂μ, u t = a := by
  obtain ⟨s, hs⟩ := (Measure.ae_ae_of_ae_prod h).exists
  exact ⟨u s, hs.mono fun _ ht => (sub_eq_zero.mp ht).symm⟩

omit [AddCommGroup T] in
/-- A constant cannot be represented by two different coefficients. -/
theorem unique_constant (u : Ω → T) {a b : T}
    (ha : ∀ᵐ t ∂μ, u t = a) (hb : ∀ᵐ t ∂μ, u t = b) : a = b := by
  obtain ⟨_, h, k⟩ := (ha.and hb).exists
  exact h.symm.trans k

/-- The compatibility equation on the fibre product forces torsion
into precisely the embedded copy of the torsion of T. -/
theorem torsion_constant [IsAddTorsionFree C] (ρ : C →+ T)
    (u : Ω → T) (w : Ω × Ω → C)
    (hw : ∀ᵐ z ∂μ.prod μ, ρ (w z) = u z.1 - u z.2)
    {n : ℕ} (hn : n ≠ 0)
    (hu : ∀ᵐ s ∂μ, n • u s = 0)
    (hz : ∀ᵐ z ∂μ.prod μ, n • w z = 0) :
    (∀ᵐ z ∂μ.prod μ, w z = 0) ∧
      ∃ a : T, n • a = 0 ∧ ∀ᵐ s ∂μ, u s = a := by
  have zero : ∀ᵐ z ∂μ.prod μ, w z = 0 := by
    refine hz.mono fun z h => nsmul_right_injective (M := C) hn ?_
    simpa using h
  have ker : ∀ᵐ z ∂μ.prod μ, u z.1 - u z.2 = 0 := by
    filter_upwards [hw, zero] with z he he'
    rw [← he, he', map_zero]
  obtain ⟨a, ha⟩ := ae_constant u ker
  refine ⟨zero, a, ?_, ha⟩
  obtain ⟨s, hs, hk⟩ := (hu.and ha).exists
  rw [← hk, hs]

end MeasureDifference
