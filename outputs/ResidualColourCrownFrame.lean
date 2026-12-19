import ResidualWideRelativeColourTwinCoreRank

namespace CanonicalResidual.ColourApexFold.CrownFrame

open WideRelativeCompletion.PairCompatibility.ObservedColour (VertexWalk VertexConnected)

set_option maxHeartbeats 500000

def roots (g : Graph) : List Nat := 0 :: 1 :: g.1.map (· + 2)

def stem (r : Nat) : Nat := 2*r+1
def tip (r : Nat) : Nat := 2*r+2
def links (r : Nat) : List Edge := [(0,stem r),(stem r,tip r)]
def original (e : Edge) : Edge := (tip (e.1+2),tip (e.2+2))

/-- The subdivided star connects the input without restricting any of its colours. -/
def frame (g : Graph) : Graph :=
  (0 :: (roots g).dedup.flatMap (fun r => [stem r,tip r]),
    (roots g).dedup.flatMap links ++ g.2.map original)

private theorem stem_pos (r : Nat) : stem r ≠ 0 := by unfold stem; omega
private theorem tip_pos (r : Nat) : tip r ≠ 0 := by unfold tip; omega
private theorem stem_ne_tip (r s : Nat) : stem r ≠ tip s := by unfold stem tip; omega
private theorem stem_eq {r s : Nat} : stem r = stem s ↔ r = s := by unfold stem; omega
private theorem tip_eq {r s : Nat} : tip r = tip s ↔ r = s := by unfold tip; omega

attribute [local simp] stem_pos tip_pos stem_ne_tip stem_eq tip_eq

private theorem tip_ne_stem (r s : Nat) : tip r ≠ stem s := (stem_ne_tip s r).symm
attribute [local simp] tip_ne_stem

theorem root_in {g : Graph} {v : Nat} (hv : v ∈ g.1) : v+2 ∈ roots g :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hv))

private theorem first_root (g : Graph) : 0 ∈ roots g := List.mem_cons_self
private theorem second_root (g : Graph) : 1 ∈ roots g := List.mem_cons_of_mem _ List.mem_cons_self

theorem vertex_form {g : Graph} {v : Nat} :
    v ∈ (frame g).1 ↔ v = 0 ∨ ∃ r ∈ roots g,v = stem r ∨ v = tip r := by
  simp only [frame,List.mem_cons,List.mem_flatMap,List.mem_dedup,List.not_mem_nil,or_false]

theorem stem_live {g : Graph} {r : Nat} (hr : r ∈ roots g) : stem r ∈ (frame g).1 :=
  vertex_form.mpr (.inr ⟨r,hr,.inl rfl⟩)

theorem tip_live {g : Graph} {r : Nat} (hr : r ∈ roots g) : tip r ∈ (frame g).1 :=
  vertex_form.mpr (.inr ⟨r,hr,.inr rfl⟩)

theorem center_live (g : Graph) : 0 ∈ (frame g).1 := vertex_form.mpr (.inl rfl)

private theorem edge_form {g : Graph} {e : Edge} :
    e ∈ (frame g).2 ↔
      (∃ r ∈ roots g,e = (0,stem r) ∨ e = (stem r,tip r)) ∨ ∃ uv ∈ g.2,e = original uv := by
  simp only [frame,List.mem_append,List.mem_flatMap,List.mem_dedup,links,List.mem_cons,List.not_mem_nil,
    or_false,List.mem_map,eq_comm]

theorem center_edge {g : Graph} {r : Nat} (hr : r ∈ roots g) : adjacent (frame g) 0 (stem r) = true :=
  adjacent_iff.mpr (.inl (edge_form.mpr (.inl ⟨r,hr,.inl rfl⟩)))

theorem stem_edge {g : Graph} {r : Nat} (hr : r ∈ roots g) : adjacent (frame g) (stem r) (tip r) = true :=
  adjacent_iff.mpr (.inl (edge_form.mpr (.inl ⟨r,hr,.inr rfl⟩)))

theorem center_adjacent {g : Graph} {x : Nat} :
    adjacent (frame g) 0 x = true ↔ ∃ r ∈ roots g,x = stem r := by
  constructor
  · intro edge
    rcases adjacent_iff.mp edge with fwd | back
    · rcases edge_form.mp fwd with ⟨r,hr,eq | eq⟩ | ⟨uv,_,eq⟩
      · exact ⟨r,hr,(Prod.mk.inj eq).2⟩
      · exact (stem_pos r (Prod.mk.inj eq).1.symm).elim
      · exact (tip_pos _ (Prod.mk.inj eq).1.symm).elim
    · rcases edge_form.mp back with ⟨r,hr,eq | eq⟩ | ⟨uv,_,eq⟩
      · exact (stem_pos r (Prod.mk.inj eq).2.symm).elim
      · exact (tip_pos r (Prod.mk.inj eq).2.symm).elim
      · exact (tip_pos _ (Prod.mk.inj eq).2.symm).elim
  · rintro ⟨r,hr,rfl⟩
    exact center_edge hr

theorem stem_tip_adjacent {g : Graph} {r s : Nat} :
    adjacent (frame g) (stem r) (tip s) = true ↔ r = s ∧ r ∈ roots g := by
  constructor
  · intro edge
    rcases adjacent_iff.mp edge with fwd | back
    · rcases edge_form.mp fwd with ⟨w,hw,eq | eq⟩ | ⟨uv,_,eq⟩
      · simp [Prod.mk.injEq] at eq
      · obtain ⟨rfl,rfl⟩ := show r = w ∧ s = w by simpa only [Prod.mk.injEq,stem_eq,tip_eq] using eq
        exact ⟨rfl,hw⟩
      · simp [original,Prod.mk.injEq] at eq
    · rcases edge_form.mp back with ⟨w,hw,eq | eq⟩ | ⟨uv,_,eq⟩
      · simp [Prod.mk.injEq] at eq
      · simp [Prod.mk.injEq] at eq
      · simp [original,Prod.mk.injEq] at eq
  · rintro ⟨rfl,hr⟩
    exact stem_edge hr

theorem stem_adjacent {g : Graph} {r x : Nat} :
    adjacent (frame g) (stem r) x = true ↔ r ∈ roots g ∧ (x = 0 ∨ x = tip r) := by
  constructor
  · intro edge
    rcases adjacent_iff.mp edge with fwd | back
    · rcases edge_form.mp fwd with ⟨w,hw,eq | eq⟩ | ⟨uv,_,eq⟩
      · exact (stem_pos r (Prod.mk.inj eq).1).elim
      · have same : r = w := stem_eq.mp (Prod.mk.inj eq).1
        subst w
        exact ⟨hw,.inr (Prod.mk.inj eq).2⟩
      · exact (stem_ne_tip _ _ (Prod.mk.inj eq).1).elim
    · rcases edge_form.mp back with ⟨w,hw,eq | eq⟩ | ⟨uv,_,eq⟩
      · have same : r = w := stem_eq.mp (Prod.mk.inj eq).2
        subst w
        exact ⟨hw,.inl (Prod.mk.inj eq).1⟩
      · exact (stem_ne_tip _ _ (Prod.mk.inj eq).2).elim
      · exact (stem_ne_tip _ _ (Prod.mk.inj eq).2).elim
  · rintro ⟨hr,rfl | rfl⟩
    · exact (adjacent_symm ..).trans (center_edge hr)
    · exact stem_edge hr

theorem tips_adjacent {g : Graph} {r s : Nat} :
    adjacent (frame g) (tip r) (tip s) = true ↔
      ∃ u v, r = u+2 ∧ s = v+2 ∧ adjacent g u v = true := by
  constructor
  · intro edge
    rcases adjacent_iff.mp edge with fwd | back
    · rcases edge_form.mp fwd with ⟨w,hw,eq | eq⟩ | ⟨uv,used,eq⟩
      · exact (tip_pos r (Prod.mk.inj eq).1).elim
      · exact (tip_ne_stem _ _ (Prod.mk.inj eq).1).elim
      · exact ⟨uv.1,uv.2,tip_eq.mp (Prod.mk.inj eq).1,tip_eq.mp (Prod.mk.inj eq).2,adjacent_iff.mpr (.inl used)⟩
    · rcases edge_form.mp back with ⟨w,hw,eq | eq⟩ | ⟨uv,used,eq⟩
      · exact (tip_pos s (Prod.mk.inj eq).1).elim
      · exact (tip_ne_stem _ _ (Prod.mk.inj eq).1).elim
      · exact ⟨uv.2,uv.1,tip_eq.mp (Prod.mk.inj eq).2,tip_eq.mp (Prod.mk.inj eq).1,adjacent_iff.mpr (.inr used)⟩
  · rintro ⟨u,v,rfl,rfl,edge⟩
    rcases adjacent_iff.mp edge with fwd | back
    · exact adjacent_iff.mpr (.inl (edge_form.mpr (.inr ⟨(u,v),fwd,rfl⟩)))
    · exact adjacent_iff.mpr (.inr (edge_form.mpr (.inr ⟨(v,u),back,rfl⟩)))

theorem frame_scoped {g : Graph} (hScope : PairQuotient.ScopedEdges g) :
    PairQuotient.ScopedEdges (frame g) := by
  intro e h
  rcases edge_form.mp h with ⟨r,hr,rfl | rfl⟩ | ⟨uv,used,rfl⟩
  · exact ⟨center_live g,stem_live hr⟩
  · exact ⟨stem_live hr,tip_live hr⟩
  · exact ⟨tip_live (root_in (hScope uv used).1),tip_live (root_in (hScope uv used).2)⟩

theorem frame_exact {g : Graph} (hScope : PairQuotient.ScopedEdges g) :
    Colourable (frame g) 3 ↔ Colourable g 3 := by
  constructor
  · rintro ⟨paint,proper⟩
    refine ⟨fun v => paint (tip (v+2)),fun u hu v hv edge => ?_⟩
    apply proper _ (tip_live (root_in hu)) _ (tip_live (root_in hv))
    rcases adjacent_iff.mp edge with fwd | back
    · exact adjacent_iff.mpr (.inl (edge_form.mpr (.inr ⟨(u,v),fwd,rfl⟩)))
    · exact adjacent_iff.mpr (.inr (edge_form.mpr (.inr ⟨(v,u),back,rfl⟩)))
  · rintro ⟨paint,proper⟩
    let finish (r : Nat) : Fin 3 := if r < 2 then 0 else paint (r-2)
    let middle (r : Nat) : Fin 3 := if finish r = 1 then 2 else 1
    let a (n : Nat) : Fin 3 := if n = 0 then 0 else if n % 2 = 0 then finish (n/2-1) else middle (n/2)
    have centerColour : a 0 = 0 := rfl
    have stemColour (r : Nat) : a (stem r) = middle r := by
      have rem : stem r % 2 = 1 := by unfold stem; omega
      have div : stem r / 2 = r := by unfold stem; omega
      simp [a,rem,div]
    have tipColour (r : Nat) : a (tip r) = finish r := by
      have rem : tip r % 2 = 0 := by unfold tip; omega
      have div : tip r / 2 - 1 = r := by unfold tip; omega
      simp [a,rem,div]
    have originalColour (v : Nat) : a (tip (v+2)) = paint v := by rw [tipColour]; simp [finish]
    have onEdge {e : Edge} (used : e ∈ (frame g).2) : a e.1 ≠ a e.2 := by
      rcases edge_form.mp used with ⟨r,hr,rfl | rfl⟩ | ⟨uv,old,rfl⟩
      · change a 0 ≠ a (stem r)
        rw [centerColour,stemColour]
        unfold middle
        split <;> decide
      · change a (stem r) ≠ a (tip r)
        rw [stemColour,tipColour]
        unfold middle
        split
        · rename_i same
          rw [same]
          decide
        · exact Ne.symm ‹finish r ≠ 1›
      · change a (tip (uv.1+2)) ≠ a (tip (uv.2+2))
        rw [originalColour,originalColour]
        exact proper _ (hScope uv old).1 _ (hScope uv old).2 (adjacent_iff.mpr (.inl old))
    refine ⟨a,fun u _ v _ edge => ?_⟩
    exact (adjacent_iff.mp edge).elim (fun h => onEdge h) (fun h => (onEdge h).symm)

theorem frame_without_isolates (g : Graph) : ∀ v ∈ (frame g).1,∃ w ∈ (frame g).1,adjacent (frame g) v w = true := by
  intro v live
  rcases vertex_form.mp live with rfl | ⟨r,hr,rfl | rfl⟩
  · exact ⟨stem 0,stem_live (first_root g),center_edge (first_root g)⟩
  · exact ⟨tip r,tip_live hr,stem_edge hr⟩
  · exact ⟨stem r,stem_live hr,(adjacent_symm ..).trans (stem_edge hr)⟩

theorem frame_connected (g : Graph) : VertexConnected (frame g) := by
  have forward (v : Nat) (hv : v ∈ (frame g).1) : VertexWalk (frame g) 0 v := by
    rcases vertex_form.mp hv with rfl | ⟨r,hr,rfl | rfl⟩
    · exact .refl
    · exact .single (center_edge hr)
    · have path : VertexWalk (frame g) 0 (stem r) := .single (center_edge hr)
      exact path.tail (stem_edge hr)
  have backward (v : Nat) (hv : v ∈ (frame g).1) : VertexWalk (frame g) v 0 := by
    rcases vertex_form.mp hv with rfl | ⟨r,hr,rfl | rfl⟩
    · exact .refl
    · exact .single ((adjacent_symm ..).trans (center_edge hr))
    · have path : VertexWalk (frame g) (tip r) (stem r) := .single ((adjacent_symm ..).trans (stem_edge hr))
      exact path.tail ((adjacent_symm ..).trans (center_edge hr))
  exact fun u hu v hv => (backward u hu).trans (forward v hv)

theorem frame_distinct_neighbourhoods (g : Graph) :
    ∀ u ∈ (frame g).1,∀ v ∈ (frame g).1,
      (∀ w ∈ (frame g).1,adjacent (frame g) u w = adjacent (frame g) v w) → u = v := by
  have centerStem {r : Nat} (hr : r ∈ roots g)
      (same : ∀ w ∈ (frame g).1,adjacent (frame g) 0 w = adjacent (frame g) (stem r) w) : False := by
    have edge := (same 0 (center_live g)).trans ((adjacent_symm ..).trans (center_edge hr))
    obtain ⟨s,_,eq⟩ := center_adjacent.mp edge
    exact stem_pos s eq.symm
  have centerTip {r : Nat}
      (same : ∀ w ∈ (frame g).1,adjacent (frame g) 0 w = adjacent (frame g) (tip r) w) : False := by
    obtain ⟨s,hs,off⟩ : ∃ s ∈ roots g,s ≠ r := by
      by_cases isZero : r = 0
      · exact ⟨1,second_root g,by omega⟩
      · exact ⟨0,first_root g,fun eq => isZero eq.symm⟩
    have edge := (same (stem s) (stem_live hs)).symm.trans (center_edge hs)
    have back : adjacent (frame g) (stem s) (tip r) = true := (adjacent_symm ..).trans edge
    exact off (stem_tip_adjacent.mp back).1
  have stemTip {r s : Nat} (hr : r ∈ roots g)
      (same : ∀ w ∈ (frame g).1,adjacent (frame g) (stem r) w = adjacent (frame g) (tip s) w) : False := by
    have edge := (same 0 (center_live g)).symm.trans ((adjacent_symm ..).trans (center_edge hr))
    obtain ⟨w,_,eq⟩ := center_adjacent.mp (show adjacent (frame g) 0 (tip s) = true from (adjacent_symm ..).trans edge)
    exact tip_ne_stem s w eq
  intro u hu v hv same
  obtain rfl | ⟨r,hr,rfl | rfl⟩ := vertex_form.mp hu <;>
    obtain rfl | ⟨s,hs,rfl | rfl⟩ := vertex_form.mp hv
  · rfl
  · exact (centerStem hs same).elim
  · exact (centerTip same).elim
  · exact (centerStem hr (fun w hw => (same w hw).symm)).elim
  · have edge := (same _ (tip_live hr)).symm.trans (stem_edge hr)
    exact congrArg stem (stem_tip_adjacent.mp edge).1.symm
  · exact (stemTip hr same).elim
  · exact (centerTip (fun w hw => (same w hw).symm)).elim
  · exact (stemTip hs (fun w hw => (same w hw).symm)).elim
  · have edge := (same _ (stem_live hr)).symm.trans ((adjacent_symm ..).trans (stem_edge hr))
    have back : adjacent (frame g) (stem r) (tip s) = true := (adjacent_symm ..).trans edge
    exact congrArg tip (stem_tip_adjacent.mp back).1

end CanonicalResidual.ColourApexFold.CrownFrame
