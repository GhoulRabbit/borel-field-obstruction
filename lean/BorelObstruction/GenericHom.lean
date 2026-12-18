import BorelObstruction.Generic

/-! Passing from a generic equation on pairs to a homomorphism on the whole
group. The target is written additively, with no topology or countability
assumptions. -/
open Filter Set TopologicalSpace GenericValue
namespace GenericHom

/-- The comeager-section direction of Kuratowski--Ulam. -/
theorem sections {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SecondCountableTopology Y] {p : X × Y → Prop}
    (hp : ∀ᶠ z in residual (X × Y), p z) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, p (x,y) := by
  obtain ⟨B,hc,he,hb⟩ := exists_countable_basis Y
  letI : Countable B := hc.to_subtype
  obtain ⟨S,ho,hd,hs,sub⟩ := mem_residual_iff.mp hp
  letI : Countable S := hs.to_subtype
  have basic (u : S) (v : B) :
      ∀ᶠ x in residual X, ∃ y ∈ v.val, (x,y) ∈ u.val := by
    let W := u.val ∩ Prod.snd ⁻¹' v.val
    have hw : IsOpen W := (ho _ u.property).inter
      ((hb.isOpen v.property).preimage continuous_snd)
    have den : Dense (Prod.fst '' W) := by
      apply dense_iff_inter_open.mpr
      intro O op live
      have nv : v.val.Nonempty := nonempty_iff_ne_empty.mpr (fun e =>
        he (e ▸ v.property))
      obtain ⟨⟨x,y⟩, ⟨hx,hy⟩, hh⟩ :=
        dense_iff_inter_open.mp (hd _ u.property) (O ×ˢ v.val)
          (op.prod (hb.isOpen v.property)) (live.prod nv)
      exact ⟨x,hx,(x,y),⟨hh,hy⟩,rfl⟩
    have hg : ∀ᶠ x in residual X, x ∈ Prod.fst '' W :=
      residual_of_dense_open (isOpenMap_fst W hw) den
    filter_upwards [hg] with x h
    obtain ⟨⟨a,y⟩, ⟨hu,hv⟩, hax⟩ := h
    exact ⟨y,hv,by rw [← hax]; exact hu⟩
  have all : ∀ᶠ x in residual X, ∀ u : S, ∀ v : B,
      ∃ y ∈ v.val, (x,y) ∈ u.val :=
    eventually_countable_forall.mpr fun u =>
      eventually_countable_forall.mpr (basic u)
  filter_upwards [all] with x hx
  have section_good (u : S) : ∀ᶠ y in residual Y, (x,y) ∈ u.val := by
    have op : IsOpen {y : Y | (x,y) ∈ u.val} :=
      (ho _ u.property).preimage (continuous_const.prodMk continuous_id)
    apply residual_of_dense_open op
    apply dense_iff_inter_open.mpr
    rintro O openO ⟨y,hy⟩
    obtain ⟨V,hV,_,hsub⟩ := hb.exists_subset_of_mem_open hy openO
    obtain ⟨z,hz,hu⟩ := hx u ⟨V,hV⟩
    exact ⟨z,hsub hz,hu⟩
  filter_upwards [eventually_countable_forall.mpr section_good] with y hy
  exact sub (mem_sInter.mpr fun u h => hy ⟨u,h⟩)

variable {A B : Type*} [AddCommGroup A] [TopologicalSpace A]
  [ContinuousAdd A] [BaireSpace A] [SecondCountableTopology A] [AddCommGroup B]

omit [ContinuousAdd A] [SecondCountableTopology A] in
theorem witness {p : A → Prop} (h : ∀ᶠ x in residual A, p x) : ∃ x, p x := by
  obtain ⟨x,_,hp⟩ := meet isOpen_univ Set.univ_nonempty h
  exact ⟨x,hp⟩

/-- For each prescribed shift the difference has a unique generic value.
The exceptional pairs in the hypothesis may contain a full slice. -/
theorem shift (f : A → B)
    (h : ∀ᶠ z in residual (A × A), f (z.1 + z.2) = f z.1 + f z.2) (x : A) :
    ∃! b : B, ∀ᶠ y in residual A, f (x+y) - f y = b := by
  let r := Homeomorph.addLeft (x, (0:A))
  let l := (Homeomorph.prodComm A A).trans r
  have hr := (pull r.continuous r.isOpenMap).eventually h
  have hl := (pull l.continuous l.isOpenMap).eventually h
  have hh : ∀ᶠ z in residual (A × A),
      f (x+z.1) - f z.1 = f (x+z.2) - f z.2 := by
    filter_upwards [hr,hl] with z h1 h2
    change f ((x+z.1) + (0+z.2)) = f (x+z.1) + f (0+z.2) at h1
    change f ((x+z.2) + (0+z.1)) = f (x+z.2) + f (0+z.1) at h2
    rw [zero_add,add_assoc] at h1
    rw [zero_add,add_assoc,add_comm z.2 z.1] at h2
    exact sub_eq_sub_iff_add_eq_add.mpr (h1.symm.trans h2)
  obtain ⟨y,hy⟩ := witness (sections hh)
  refine ⟨f (x+y) - f y,hy.mono (fun _ a => a.symm),?_⟩
  intro d hd
  obtain ⟨z,h1,h2⟩ := witness (hy.and hd)
  exact (h1.trans h2).symm

/-- Strictification with control of a specified nonzero increment. -/
theorem strictify (f : A → B)
    (h : ∀ᶠ z in residual (A × A), f (z.1 + z.2) = f z.1 + f z.2)
    (t : A) (ht : ∀ᶠ y in residual A, f (y+t) ≠ f y) :
    ∃ H : A →+ B, H t ≠ 0 ∧
      ∀ x, ∀ᶠ y in residual A, f (x+y) - f y = H x := by
  choose H val using fun x => (shift f h x).exists
  have add (a b : A) : H (a+b) = H a + H b := by
    let l := Homeomorph.addLeft b
    have h1 := (pull l.continuous l.isOpenMap).eventually (val a)
    obtain ⟨y,h2,h3,h4⟩ := witness ((val (a+b)).and (h1.and (val b)))
    change f (a+(b+y)) - f (b+y) = H a at h3
    rw [← h2,← h3,← h4,add_assoc]
    abel
  let g : A →+ B :=
    { toFun := H
      map_add' := add
      map_zero' := by
        obtain ⟨y,hy⟩ := witness (val 0)
        simpa using hy.symm }
  refine ⟨g,?_,val⟩
  obtain ⟨y,hy,hn⟩ := witness ((val t).and ht)
  change H t ≠ 0
  rw [← hy,add_comm t y]
  exact sub_ne_zero.mpr hn

omit [ContinuousAdd A] in
/-- The homomorphism agrees on a comeager set and the difference formula
determines it at every point, even on the exceptional set. -/
theorem agreement {f : A → B} {H : A →+ B}
    (h : ∀ᶠ z in residual (A × A), f (z.1 + z.2) = f z.1 + f z.2)
    (w : ∀ x, ∀ᶠ y in residual A, f (x+y) - f y = H x) :
    ∀ᶠ x in residual A, f x = H x := by
  filter_upwards [sections h] with x hx
  obtain ⟨y,h1,h2⟩ := witness (hx.and (w x))
  change f (x+y) = f x + f y at h1
  rw [h1,add_sub_cancel_right] at h2
  exact h2

end GenericHom
