import BorelObstruction.Correction
import BorelObstruction.Strips

/-! The obstruction with the Baire hypotheses and the two strip decompositions
as inputs. All groups use additive notation, including the target group. -/
open Filter Set GenericValue
namespace NoRoots

variable {E A B D : Type*} [AddCommGroup E] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup D] [Countable D]
    [TopologicalSpace A] [ContinuousAdd A] [BaireSpace A] [BaireSpace (A × A)]

/-- Decompositions on the source and on the kernel for each neighbourhood.
The kernel condition includes every partial sum, not just individual slices. -/
def Strips (π : E →+ A) : Prop :=
  ∀ U : Set A, IsOpen U → 0 ∈ U →
    ∃ (m n : ℕ) (P : Fin m → E →+ E),
      (∀ x, ∑ i, P i x = x) ∧ (∀ i x, π (P i x) ∈ U) ∧
      ∀ x, π x = 0 → ∃ z : Fin n → E, (∑ k, z k) = x ∧
        ∀ k, π (z k) = 0 ∧ ∀ t : Finset (Fin m), π (∑ i ∈ t, P i (z k)) ∈ U

/-- Any alleged choice of lifts with category-regular defect admits a global
homomorphic lift under the strip hypothesis. No topology on B or L. -/
theorem from_defect {L : Type*} [AddCommGroup L]
    (π : E →+ A) (hs : Function.Surjective π) (hπ : Strips π)
    (p : B →+ L) (j : A →+ L)
    (ι : D →+ B) (hi : Function.Injective ι) (hz : ∀ d, p (ι d) = 0)
    (s : A → B) (roots : ∀ a, p (s a) = j a)
    (c : A → A → D) (defect : ∀ a b, ι (c a b) = s a + s b - s (a+b))
    (jointBP : Good (fun z : A × A => c z.1 z.2))
    (bp1 : ∀ h, Good (fun x => c x h)) (bp2 : ∀ h, Good (c h)) :
    ∃ S : A →+ B, ∀ a, p (S a) = j a := by
  have coc : ∀ x h y, c x h + c (x+h) y = c h y + c x (h+y) := by
    intro x h y
    apply hi
    rw [map_add, map_add, defect, defect, defect, defect, add_assoc x h y]
    abel
  obtain ⟨U,b,ho,h0,hb⟩ := LocalCorrection.correct c jointBP bp1 bp2 coc
  let l : A → B := fun a => s a - ι (b a)
  have hl : ∀ a d, a ∈ U → d ∈ U → a+d ∈ U → l (a+d) = l a + l d := by
    intro a d ha hd had
    have h := defect a d
    rw [hb a d ha hd had, map_sub, map_add] at h
    have q := (eq_sub_iff_add_eq.mp h)
    change s (a+d) - ι (b (a+d)) = (s a - ι (b a)) + (s d - ι (b d))
    have h' : s (a+d) = s a + s d - (ι (b a) + ι (b d) - ι (b (a+d))) :=
      eq_sub_iff_add_eq.mpr ((add_comm _ _).trans q)
    rw [h']
    abel
  have l0 : l 0 = 0 := by
    have h := hl 0 0 h0 h0 (by simpa using h0)
    rw [zero_add] at h
    exact add_left_cancel ((add_zero (l 0)).trans h).symm
  have proj : ∀ a ∈ U, p (l a) = j a := by
    intro a _
    change p (s a - ι (b a)) = _
    rw [map_sub, hz, sub_zero, roots]
  obtain ⟨m,n,P,part,small,thin⟩ := hπ U ho h0
  exact StripLift.strip_lift π hs p j U l l0 hl proj P part small thin

/-- In multiplicative notation, s(a)^q = j(a) is impossible if the given
torsion element maps nontrivially and the defect has the stated regularity. -/
theorem no_roots (π : E →+ A) (hs : Function.Surjective π) (hπ : Strips π)
    (q : ℕ) (t : A) (j : A →+ B) (ht : q • t = 0) (hne : j t ≠ 0)
    (ι : D →+ B) (hi : Function.Injective ι) (hz : ∀ d, q • ι d = 0)
    (s : A → B) (roots : ∀ a, q • s a = j a)
    (c : A → A → D) (defect : ∀ a b, ι (c a b) = s a + s b - s (a+b))
    (jointBP : Good (fun z : A × A => c z.1 z.2))
    (bp1 : ∀ h, Good (fun x => c x h)) (bp2 : ∀ h, Good (c h)) : False := by
  let p : B →+ B := {
    toFun := fun x => q • x
    map_zero' := by simp
    map_add' := by intros; simp [smul_add] }
  obtain ⟨S,hS⟩ := from_defect π hs hπ p j ι hi hz s roots c defect jointBP bp1 bp2
  exact StripLift.torsion_obstruction q t j ht hne S hS

end NoRoots
