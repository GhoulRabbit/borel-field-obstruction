import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! The Baire property is expressed directly by open representatives modulo
a meagre set. We use it both on the product and on every fixed slice. -/
open Filter Set
namespace GenericValue

variable {X Y D : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Baire property of each fibre, for discrete coefficients. -/
def Good (f : X → D) : Prop := ∀ d, ∃ V : Set X, IsOpen V ∧
    ∀ᶠ x in residual X, (x ∈ V ↔ f x = d)

/-- Pull a generic assertion back by an open continuous map. -/
theorem pull {f : X → Y} (hc : Continuous f) (ho : IsOpenMap f) :
    Tendsto f (residual X) (residual Y) := by
  apply le_countableGenerate_iff_of_countableInterFilter.mpr
  rintro W ⟨hw, hd⟩
  exact residual_of_dense_open (hw.preimage hc) (hd.preimage ho)

theorem meet [BaireSpace X] {O : Set X} (ho : IsOpen O) (hn : O.Nonempty)
    {p : X → Prop} (hp : ∀ᶠ x in residual X, p x) : ∃ x ∈ O, p x := by
  have d : Dense {x | p x} := dense_of_mem_residual hp
  exact d.inter_open_nonempty O ho hn

theorem joint [Countable D] {f : X → D} (hf : Good f) :
    ∃ W : D → Set X, (∀ d, IsOpen (W d)) ∧
      ∀ᶠ x in residual X, ∀ d, x ∈ W d ↔ f x = d := by
  unfold Good at hf
  choose W h1 h2 using hf
  exact ⟨W, h1, eventually_countable_forall.mpr h2⟩

theorem popular [Countable D] [BaireSpace X] {f : X → D} (hf : Good f)
    {O : Set X} (ho : IsOpen O) (hn : O.Nonempty) :
    ∃ d, ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ O ∧
      ∀ᶠ x in residual X, x ∈ W → f x = d := by
  obtain ⟨V, hv, hg⟩ := joint hf
  obtain ⟨a, ha, h⟩ := meet ho hn hg
  refine ⟨f a, O ∩ V (f a), ho.inter (hv _), ⟨a, ha, (h _).mpr rfl⟩,
    inter_subset_left, ?_⟩
  exact hg.mono fun _ hx hy => (hx _).mp hy.2

/-- Generic agreement on a rectangle forces one generic value in the first factor. -/
theorem rectangle [Countable D] [BaireSpace Y] [BaireSpace (X × Y)]
    {f : X → D} {g : Y → D} (hf : Good f) (hg : Good g)
    {O : Set X} {V : Set Y} (ho : IsOpen O) (hv : IsOpen V) (hn : V.Nonempty)
    (h : ∀ᶠ z in residual (X × Y), z.1 ∈ O → z.2 ∈ V → f z.1 = g z.2) :
    ∃ d, ∀ᶠ x in residual X, x ∈ O → f x = d := by
  obtain ⟨d, V', hv', hn', sub, gen⟩ := popular hg hv hn
  obtain ⟨W, hw, hw'⟩ := joint hf
  have h1 := (pull (continuous_fst : Continuous (@Prod.fst X Y)) isOpenMap_fst).eventually hw'
  have h2 := (pull (continuous_snd : Continuous (@Prod.snd X Y)) isOpenMap_snd).eventually gen
  refine ⟨d, hw'.mono ?_⟩
  intro a ha hao
  have he : (O ∩ W (f a)).Nonempty := ⟨a, hao, (ha _).mpr rfl⟩
  obtain ⟨z, ⟨⟨ho1, hw1⟩, hv1⟩, hz, hc, hd⟩ :=
    meet ((ho.inter (hw (f a))).prod hv') (he.prod hn') (h.and (h1.and h2))
  exact ((hc _).mp hw1).symm.trans ((hz ho1 (sub hv1)).trans (hd hv1))

end GenericValue
