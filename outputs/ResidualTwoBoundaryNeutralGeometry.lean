import ResidualTwoBoundaryNeutralPadding

namespace CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding

open Cslib.Logic.PL
open CanonicalResidual.FourLiteralCollapse
open DistinctSupports (support support_mem)

theorem own {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f) : gadget t ⊆ pad cap f :=
  fun _ hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,used,hr⟩)

theorem name_owner {cap : Nat} {f : CNF Nat} {x : Nat} (seen : x ∈ (pad cap f).vars) :
    ∃ t ∈ tags cap f, x ∈ scope t := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp seen
  rcases List.mem_append.mp hr with body | extra
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp body
    obtain ⟨⟨v,bit⟩,used,eq⟩ := List.mem_map.mp hl
    have name : source v = x := congrArg Prod.fst eq
    have sourceOn : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s,hs,bit,used⟩)
    have spokeOn : source v ∈ spokes cap f := List.mem_append_left _ (List.mem_map_of_mem sourceOn)
    exact ⟨some (source v,false),spoke_tag spokeOn false,Finset.mem_image.mpr ⟨0,by decide,by simpa [place,ends] using name⟩⟩
  · obtain ⟨t,ht,used⟩ := List.mem_flatMap.mp extra
    exact ⟨t,ht,row_scope used (support_mem.mpr ⟨(x,b),hl,rfl⟩)⟩

private theorem cooccur {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {x y : Nat} (a : x ∈ scope t) (b : y ∈ scope t) :
    ∃ r ∈ pad cap f, (∃ bit : Bool,(x,bit) ∈ r) ∧ (∃ bit : Bool,(y,bit) ∈ r) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp b
  have first := List.all_eq_true.mp TwoBoundaryNeutral.every_pair_incident u
    (List.mem_range.mpr (Finset.mem_range.mp hu))
  have second := List.all_eq_true.mp first v (List.mem_range.mpr (Finset.mem_range.mp hv))
  obtain ⟨r,hr,found⟩ := List.any_eq_true.mp second
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp found
  obtain ⟨⟨p,pb⟩,hp,eq⟩ := List.any_eq_true.mp left
  obtain ⟨⟨q,qb⟩,hq,same⟩ := List.any_eq_true.mp right
  have a : p = u := beq_iff_eq.mp eq
  have b : q = v := beq_iff_eq.mp same
  subst p
  subst q
  exact ⟨r.relabel (place t),own used (List.mem_map_of_mem hr),
    ⟨pb,List.mem_map_of_mem (f := Prod.map (place t) id) hp⟩,
    ⟨qb,List.mem_map_of_mem (f := Prod.map (place t) id) hq⟩⟩

theorem scope_active {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f) {x : Nat}
    (seen : x ∈ scope t) : x ∈ (pad cap f).distinctVars := by
  obtain ⟨r,hr,⟨b,hl⟩,_⟩ := cooccur used seen seen
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)

private theorem edgeIn {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {root x y : Nat} (a : x ∈ scope t) (b : y ∈ scope t) (xoff : x ≠ root) (yoff : y ≠ root) :
    Relation.ReflTransGen (TwoBoundaryNeutral.edge (pad cap f) root) x y :=
  .single ⟨xoff,yoff,cooccur used a b⟩

private theorem left_scope (t : Tag) : (ends t).1 ∈ scope t := ports_subset t (by simp [ports])

private theorem right_scope (t : Tag) : (ends t).2 ∈ scope t := ports_subset t (by simp [ports])

private theorem hub_scope (b : Bool) : hub b ∈ scope none := by
  cases b
  · exact left_scope none
  · exact right_scope none

private theorem reverse_walk {f : CNF Nat} {root u v : Nat} (walk : Relation.ReflTransGen (TwoBoundaryNeutral.edge f root) u v) :
    Relation.ReflTransGen (TwoBoundaryNeutral.edge f root) v u := by
  induction walk with
  | refl => exact .refl
  | tail _ e reverse =>
    obtain ⟨a,b,r,hr,left,right⟩ := e
    exact (Relation.ReflTransGen.single ⟨b,a,r,hr,right,left⟩).trans reverse

theorem pad_connected (cap : Nat) (f : CNF Nat) : TwoBoundaryNeutral.connectedAway (pad cap f) := by
  intro cut _ u hu v hv uOff vOff
  let anchor := if hub false = cut then true else false
  have openAnchor : hub anchor ≠ cut := by
    dsimp only [anchor]
    split
    · rename_i removed
      rw [← removed]
      decide
    · assumption
  have base : (none : Tag) ∈ tags cap f := List.mem_cons_self
  have reaches {x : Nat} (hx : x ∈ (pad cap f).distinctVars) (outside : x ≠ cut) :
      Relation.ReflTransGen (TwoBoundaryNeutral.edge (pad cap f) cut) x (hub anchor) := by
    obtain ⟨t,ht,present⟩ := name_owner (CNF.mem_distinctVars.mp hx)
    rcases t with _ | ⟨s,b⟩
    · exact edgeIn base present (hub_scope anchor) outside openAnchor
    · by_cases live : hub b ≠ cut
      · exact (edgeIn ht present (right_scope _) outside live).trans
          (edgeIn base (hub_scope b) (hub_scope anchor) live openAnchor)
      · have equal : hub b = cut := not_ne_iff.mp live
        have spokeLegal : isSpoke s := tag_legal ht
        have spokeLive : s ≠ cut := fun hit => spoke_not_hub spokeLegal b (hit.trans equal.symm)
        have spokeOn : s ∈ spokes cap f := by
          rcases List.mem_cons.mp ht with bad | listed
          · cases bad
          obtain ⟨w,hw,hwList⟩ := List.mem_flatMap.mp listed
          simp only [List.mem_cons,List.not_mem_nil,or_false,Option.some.injEq,Prod.mk.injEq] at hwList
          rcases hwList with h | h <;> exact h.1.symm ▸ hw
        have attach := spoke_tag spokeOn anchor
        exact (edgeIn ht present (left_scope _) outside spokeLive).trans
          (edgeIn attach (left_scope _) (right_scope _) spokeLive openAnchor)
  exact (reaches hu uOff).trans (reverse_walk (reaches hv vOff))

theorem pad_large (cap : Nat) (f : CNF Nat) : cap+1 < (pad cap f).numVars := by
  have grows : (Finset.range (cap+2)).image spare ⊆ (pad cap f).distinctVars.toFinset := by
    intro x seen
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp seen
    have spokeOn : spare s ∈ spokes cap f := List.mem_append_right _
      (List.mem_map_of_mem (List.mem_range.mpr (Finset.mem_range.mp hs)))
    have stays := scope_active (spoke_tag spokeOn false) (left_scope (some (spare s,false)))
    exact List.mem_toFinset.mpr stays
  have lower := Finset.card_le_card grows
  rw [Finset.card_image_of_injective _ spare_inj,Finset.card_range,
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] at lower
  omega

theorem one_boundary_fixed (cap : Nat) (f : CNF Nat) : run cap (pad cap f) = pad cap f :=
  TwoBoundaryNeutral.connected_fixed (pad_large cap f) (pad_connected cap f)

end CanonicalResidual.OneTerminalBatch.TwoBoundaryPadding
