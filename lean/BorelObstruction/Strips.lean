import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A finite decomposition turns local lift data into a global lift.
No topology on the codomain is used. -/
open Finset
namespace StripLift

variable {E A B L : Type*} [AddCommGroup E] [AddCommGroup A]
  [AddCommGroup B] [AddCommGroup L]
  {ι κ : Type*}

/-- Partial sums in the neighbourhood suffice to recover the image of a sum. -/
theorem local_sum {U : Set A} {l : A → B}
    (l0 : l 0 = 0)
    (hl : ∀ a b, a ∈ U → b ∈ U → a+b ∈ U → l (a+b) = l a + l b)
    (f : ι → A) (s : Finset ι)
    (h : ∀ t ⊆ s, ∑ i ∈ t, f i ∈ U) :
    l (∑ i ∈ s, f i) = ∑ i ∈ s, l (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using l0
  | @insert a t ha ih =>
    have ht : t ⊆ insert a t := subset_insert _ _
    have hp : f a ∈ U := by
      simpa using h {a} (singleton_subset_iff.mpr (mem_insert_self a t))
    have hall := h _ (Subset.refl (insert a t))
    rw [sum_insert ha] at hall
    rw [sum_insert ha, sum_insert ha, hl _ _ hp (h t ht) hall,
      ih (fun s hs => h s (hs.trans ht))]

/-- A section on a neighbourhood pulls back piecewise to every strip.
A second decomposition of the kernel makes the extension descend. -/
theorem strip_lift [Fintype ι] [Fintype κ] (π : E →+ A) (surj : Function.Surjective π)
    (p : B →+ L) (j : A →+ L)
    (U : Set A) (l : A → B) (l0 : l 0 = 0)
    (hl : ∀ a b, a ∈ U → b ∈ U → a+b ∈ U → l (a+b) = l a + l b)
    (proj : ∀ a ∈ U, p (l a) = j a)
    (P : ι → E →+ E) (part : ∀ x, ∑ i, P i x = x)
    (small : ∀ i x, π (P i x) ∈ U)
    (thin : ∀ x, π x = 0 → ∃ z : κ → E, (∑ k, z k) = x ∧
      ∀ k, π (z k) = 0 ∧ ∀ t : Finset ι, π (∑ i ∈ t, P i (z k)) ∈ U) :
    ∃ S : A →+ B, ∀ a, p (S a) = j a := by
  classical
  let T : E →+ B := {
    toFun := fun x => ∑ i, l (π (P i x))
    map_zero' := by simp [l0]
    map_add' := by
      intro x y
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h := small i (x+y)
      rw [map_add, map_add] at h ⊢
      exact hl _ _ (small i x) (small i y) h }
  have hT : ∀ x, p (T x) = j (π x) := by
    intro x
    change p (∑ i, l (π (P i x))) = _
    rw [map_sum]
    calc
      _ = ∑ i, j (π (P i x)) := Finset.sum_congr rfl fun i _ => proj _ (small i x)
      _ = _ := by rw [← map_sum, ← map_sum, part]
  have hker : ∀ x, π x = 0 → T x = 0 := by
    intro x hx
    obtain ⟨z, hz, hs⟩ := thin x hx
    rw [← hz, map_sum]
    apply Finset.sum_eq_zero
    intro k _
    change ∑ i, l (π (P i (z k))) = 0
    have hmem : ∀ t : Finset ι, t ⊆ univ → ∑ i ∈ t, π (P i (z k)) ∈ U := by
      intro t _
      rw [← map_sum]
      exact (hs k).2 t
    rw [← local_sum l0 hl (fun i => π (P i (z k))) univ hmem,
        ← map_sum, part, (hs k).1, l0]
  have hsame : ∀ x y, π x = π y → T x = T y := by
    intro x y h
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hker _ (by rw [map_sub, h, sub_self])
  choose r hr using surj
  let S : A →+ B := {
    toFun := fun a => T (r a)
    map_zero' := hker _ (hr 0)
    map_add' := by
      intro a b
      rw [← map_add]
      apply hsame
      rw [hr, map_add, hr, hr] }
  refine ⟨S, ?_⟩
  intro a
  change p (T (r a)) = _
  rw [hT, hr]

/-- No homomorphic choice of roots can cover nonzero q-torsion. -/
theorem torsion_obstruction (q : ℕ) (t : A) (j : A →+ B)
    (ht : q • t = 0) (hne : j t ≠ 0)
    (S : A →+ B) (h : ∀ a, q • S a = j a) : False := by
  apply hne
  rw [← h t, ← map_nsmul, ht, map_zero]

end StripLift
