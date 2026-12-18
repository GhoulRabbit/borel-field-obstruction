import BorelObstruction.Generic

/-! Local correction by category, with all three translated identity
sets used at the end. No fixed exceptional set of increments is allowed. -/
open Filter Set GenericValue
namespace LocalCorrection

variable {A D : Type*} [AddCommGroup A] [TopologicalSpace A]
  [ContinuousAdd A] [BaireSpace A] [BaireSpace (A × A)]
  [AddCommGroup D] [Countable D]

/-- A countable-valued defect with Baire fibres, jointly and on all fixed
sections, is an exact coboundary on some open identity neighbourhood. -/
theorem correct (c : A → A → D)
    (jointBP : Good (fun z : A × A => c z.1 z.2))
    (bp1 : ∀ h, Good (fun x => c x h)) (bp2 : ∀ h, Good (c h))
    (coc : ∀ x h y, c x h + c (x+h) y = c h y + c x (h+y)) :
    ∃ (U : Set A) (b : A → D), IsOpen U ∧ 0 ∈ U ∧
      ∀ h k, h ∈ U → k ∈ U → h+k ∈ U → c h k = b h + b k - b (h+k) := by
  classical
  obtain ⟨d, R, hr, ⟨⟨a, e⟩, hae⟩, _, hd⟩ :=
    popular jointBP isOpen_univ Set.univ_nonempty
  obtain ⟨O,V,ho,hv,ha,he,sub⟩ := isOpen_prod_iff.mp hr a e hae
  obtain ⟨O',U₁,ho',hu₁,ha',h₁,sub₁⟩ :=
    isOpen_prod_iff.mp (ho.preimage continuous_add) a 0 (by simpa using ha)
  obtain ⟨U₂,V',hu₂,hv',h₂,he',sub₂⟩ :=
    isOpen_prod_iff.mp (hv.preimage continuous_add) 0 e (by simpa using he)
  let U := (U₁ ∩ U₂) ∩ (fun h => a + h) ⁻¹' O'
  have Uo : IsOpen U :=
    (hu₁.inter hu₂).inter (ho'.preimage (continuous_const.add continuous_id))
  have U0 : (0:A) ∈ U := ⟨⟨h₁,h₂⟩,show a + 0 ∈ O' from by simpa using ha'⟩
  have gen : ∀ h : A, ∃ b, ∀ᶠ x in residual A, h ∈ U → x ∈ O' → c x h = b := by
    intro h
    by_cases hh : h ∈ U
    · let r := Homeomorph.addRight (h,(0:A))
      let l := Homeomorph.addLeft ((0:A),h)
      have er := (pull r.continuous r.isOpenMap).eventually hd
      have el := (pull l.continuous l.isOpenMap).eventually hd
      have agree : ∀ᶠ z in residual (A × A),
          z.1 ∈ O' → z.2 ∈ V' → c z.1 h = c h z.2 := by
        filter_upwards [er,el] with z zr zl
        intro hx hy
        have hxr : z.1 + h ∈ O := @sub₁ (z.1,h) ⟨hx,hh.1.1⟩
        have hyr : z.2 ∈ V := by
          have t : 0 + z.2 ∈ V := @sub₂ (0,z.2) ⟨h₂,hy⟩
          simpa using t
        have hxl : z.1 ∈ O := by
          have t : z.1 + 0 ∈ O := @sub₁ (z.1,0) ⟨hx,h₁⟩
          simpa using t
        have hyl : h + z.2 ∈ V := @sub₂ (h,z.2) ⟨hh.1.2,hy⟩
        have hR : c (z.1+h) z.2 = d := by
          have t := zr (show r z ∈ R from
            sub (show r z ∈ O ×ˢ V from ⟨hxr,show z.2 + 0 ∈ V from by simpa using hyr⟩))
          simpa [r] using t
        have hL : c z.1 (h+z.2) = d := by
          have t := zl (show l z ∈ R from
            sub (show l z ∈ O ×ˢ V from ⟨show 0 + z.1 ∈ O from by simpa using hxl,hyl⟩))
          simpa [l] using t
        have ht := coc z.1 h z.2
        rw [hR,hL] at ht
        exact add_right_cancel ht
      obtain ⟨b,hb⟩ := rectangle (bp1 h) (bp2 h) ho' hv' ⟨e,he'⟩ agree
      exact ⟨b,hb.mono fun _ t _ => t⟩
    · exact ⟨0,Eventually.of_forall fun _ hu => (hh hu).elim⟩
  choose b hb using gen
  refine ⟨U,b,Uo,U0,?_⟩
  intro h k hh hk hhk
  let r := Homeomorph.addRight h
  have tr := (pull r.continuous r.isOpenMap).eventually (hb k)
  obtain ⟨x,⟨hx,hxh⟩,p,q,s⟩ := meet (ho'.inter (ho'.preimage r.continuous))
    ⟨a,ha',hh.2⟩ ((hb h).and (tr.and (hb (h+k))))
  have eq := coc x h k
  have q' : c (x+h) k = b k := q hk hxh
  rw [p hh hx,q',s hhk hx] at eq
  exact (eq_sub_iff_add_eq.mpr eq.symm)

end LocalCorrection
