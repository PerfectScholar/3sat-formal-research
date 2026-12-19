import ResidualThreeBoundaryNeutralPadding

namespace CanonicalResidual.TwoTerminal.ThreeBoundaryPadding

open Cslib.Logic.PL
open ThreeBoundaryNeutral (away edge connectorEdge liveConnectorEdge remains)
open DistinctSupports (support support_mem)

set_option maxHeartbeats 850000

abbrev Walk (f : CNF Nat) (cut : Ends) := Relation.ReflTransGen (edge f cut)

theorem name_owner {cap : Nat} {f : CNF Nat} {x : Nat} (seen : x ∈ (pad cap f).vars) :
    ∃ t ∈ tags cap f, x ∈ scope t := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp seen
  rcases List.mem_append.mp hr with body | extra
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp body
    obtain ⟨⟨v,bit⟩,used,eq⟩ := List.mem_map.mp hl
    have eqName : source v = x := congrArg Prod.fst eq
    have active : v ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨s,hs,bit,used⟩)
    have attach : (2*v,0) ∈ tags cap f :=
      tags_mem.mpr ⟨List.mem_append_left _ (List.mem_map_of_mem active),by change 0 < 3; decide⟩
    refine ⟨(2*v,0),attach,ports_subset _ ?_⟩
    rw [← eqName]
    simp [source,ports,slots]
  · obtain ⟨t,ht,used⟩ := List.mem_flatMap.mp extra
    exact ⟨t,ht,row_scope used (support_mem.mpr ⟨(x,b),hl,rfl⟩)⟩

theorem cooccur {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {x y : Nat} (a : x ∈ scope t) (b : y ∈ scope t) :
    ∃ r ∈ pad cap f, (∃ bit : Bool,(x,bit) ∈ r) ∧ (∃ bit : Bool,(y,bit) ∈ r) := by
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp b
  have first := List.all_eq_true.mp ThreeBoundaryNeutral.every_pair_incident u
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

private theorem atBlock {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {cut : Ends} {u v : Nat} (hu : u ∈ scope t) (hv : v ∈ scope t)
    (a : away cut u) (b : away cut v) : Walk (pad cap f) cut u v :=
  .single ⟨a,b,cooccur used hu hv⟩

private theorem connector_layout :
    ThreeBoundaryNeutral.connector = (List.range 3).map (fun j => [j,j+3,next j+3]) := rfl

private theorem usingConnector {cap : Nat} {f : CNF Nat} {s : Nat} (used : s ∈ connectors cap f)
    {cut : Ends} {u v : Nat} (linked : connectorEdge u v = true)
    (a : away cut (label s u)) (b : away cut (label s v)) :
    Walk (pad cap f) cut (label s u) (label s v) := by
  unfold connectorEdge at linked
  rw [connector_layout] at linked
  obtain ⟨r,hr,two⟩ := List.any_eq_true.mp linked
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  obtain ⟨uIn,vIn⟩ := Bool.and_eq_true_iff.mp two
  have onU : u ∈ slots j := by simpa [slots] using List.contains_iff_mem.mp uIn
  have onV : v ∈ slots j := by simpa [slots] using List.contains_iff_mem.mp vIn
  exact atBlock (t := (s,j)) (tags_mem.mpr ⟨used,List.mem_range.mp hj⟩)
    (ports_subset _ (Finset.mem_image.mpr ⟨u,onU,rfl⟩))
    (ports_subset _ (Finset.mem_image.mpr ⟨v,onV,rfl⟩)) a b

private theorem three_choices (cut : Ends) {a b c : Nat} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    away cut a ∨ away cut b ∨ away cut c := by
  unfold away
  grind

private theorem codify (s name : Nat) :
    ∃ i : Fin 7, ∀ v < 6, (label s v = name ↔ v = i.val) := by
  by_cases present : ∃ v < 6,label s v = name
  · obtain ⟨v,hv,eq⟩ := present
    refine ⟨⟨v,by omega⟩,fun w _ => ?_⟩
    rw [← eq,(label_inj s).eq_iff]
  · exact ⟨6,fun v hv => ⟨fun eq => (present ⟨v,hv,eq⟩).elim,fun eq => (by omega : False).elim⟩⟩

private theorem localToShared {cap : Nat} {f : CNF Nat} {s : Nat} (used : s ∈ connectors cap f)
    {cut : Ends} {i : Nat} (lower : 3 ≤ i) (upper : i < 6) (live : away cut (label s i)) :
    ∃ j < 3, away cut j ∧ Walk (pad cap f) cut (label s i) j := by
  obtain ⟨a,ha⟩ := codify s cut.1
  obtain ⟨b,hb⟩ := codify s cut.2
  have agree {v : Nat} (hv : v < 6) : remains a.val b.val v = true ↔ away cut (label s v) := by
    simp [remains,away,ha v hv,hb v hv]
  let li : Fin 3 := ⟨i-3,by omega⟩
  have same : li.val+3 = i := by dsimp [li]; omega
  have outcome := ThreeBoundaryNeutral.connector_local_to_live_shared a b li
    (by rw [same]; exact (agree upper).mpr live)
  rw [same] at outcome
  obtain ⟨hub,hh,moves⟩ := List.any_eq_true.mp outcome
  have hubBound := List.mem_range.mp hh
  have hubEq := @label_hub s hub hubBound
  have translate {u v : Nat} (hu : u < 6) (hv : v < 6) (go : liveConnectorEdge a.val b.val u v = true) :
      away cut (label s v) ∧ Walk (pad cap f) cut (label s u) (label s v) := by
    unfold liveConnectorEdge at go
    obtain ⟨ab,link⟩ := Bool.and_eq_true_iff.mp go
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ab
    exact ⟨(agree hv).mp right,usingConnector used link ((agree hu).mp left) ((agree hv).mp right)⟩
  refine ⟨hub,hubBound,?_⟩
  rw [← hubEq]
  rcases Bool.or_eq_true_iff.mp moves with direct | via
  · exact translate upper (by omega) direct
  · obtain ⟨via,viaIn,both⟩ := List.any_eq_true.mp via
    obtain ⟨k,kIn,rfl⟩ := List.mem_map.mp viaIn
    have bound := List.mem_range.mp kIn
    obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨liveLast,endPath⟩ := translate (by omega) (by omega) last
    exact ⟨liveLast,(translate upper (by omega) first).2.trans endPath⟩

private theorem spare_connector {cap : Nat} {f : CNF Nat} {s : Nat} (small : s < cap+3) :
    spare s ∈ connectors cap f :=
  List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr small))

private theorem sharedToShared {cap : Nat} {f : CNF Nat} (cut : Ends)
    {x y : Nat} (hx : x < 3) (hy : y < 3) (xLive : away cut x) (yLive : away cut y) :
    Walk (pad cap f) cut x y := by
  by_cases identical : x = y
  · subst y
    exact .refl
  have clean := three_choices (cut.1 / 64,cut.2 / 64) (a := spare 0) (b := spare 1) (c := spare 2)
    (by decide) (by decide) (by decide)
  obtain ⟨q,qIn,no⟩ : ∃ q < 3, away (cut.1 / 64,cut.2 / 64) (spare q) := by
    rcases clean with h | h | h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  let s := spare q
  have used : s ∈ connectors cap f := spare_connector (by omega : q < cap+3)
  let a : Fin 3 := ⟨x,hx⟩
  let b : Fin 3 := ⟨y,hy⟩
  have paths := ThreeBoundaryNeutral.connector_shared_to_shared a b (fun eq => identical (congrArg Fin.val eq))
  obtain ⟨mid,hm,both⟩ := List.any_eq_true.mp paths
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
  have jBound := List.mem_range.mp hj
  have insideDiv : label s (j+3) / 64 = s := by rw [label_local (by omega)]; omega
  have midLive : away cut (label s (j+3)) :=
    ⟨fun hit => no.1 (insideDiv.symm.trans (congrArg (· / 64) hit)),
      fun hit => no.2 (insideDiv.symm.trans (congrArg (· / 64) hit))⟩
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp both
  have aEq : label s a.val = x := label_hub hx
  have bEq : label s b.val = y := label_hub hy
  have firstPath := usingConnector used first (aEq.symm ▸ xLive) midLive
  have lastPath := usingConnector used last midLive (bEq.symm ▸ yLive)
  exact aEq ▸ bEq ▸ firstPath.trans lastPath

private theorem portToShared {cap : Nat} {f : CNF Nat} {t : Tag} (used : t ∈ tags cap f)
    {cut : Ends} {u : Nat} (port : u ∈ ports t) (live : away cut u) :
    ∃ j < 3, away cut j ∧ Walk (pad cap f) cut u j := by
  have legal : t.2 < 3 := tag_legal used
  have nextLegal := next_small legal
  have part := (tags_mem.mp used).1
  rcases port_cases port with rfl | rfl | rfl
  · rw [label_hub legal] at live ⊢
    exact ⟨t.2,legal,live,.refl⟩
  · exact localToShared part (by omega) (by omega) live
  · exact localToShared part (by omega) (by omega) live

private theorem reverseWalk {f : CNF Nat} {cut : Ends} {u v : Nat} (h : Walk f cut u v) :
    Walk f cut v u := by
  induction h with
  | refl => exact .refl
  | tail _ e reverse =>
    obtain ⟨a,b,r,hr,left,right⟩ := e
    exact (Relation.ReflTransGen.single ⟨b,a,r,hr,right,left⟩).trans reverse

theorem pad_walk {cap : Nat} {f : CNF Nat} (cut : Ends) {u v : Nat}
    (hu : u ∈ (pad cap f).distinctVars) (hv : v ∈ (pad cap f).distinctVars)
    (uLive : away cut u) (vLive : away cut v) : Walk (pad cap f) cut u v := by
  have toShared {x : Nat} (active : x ∈ (pad cap f).distinctVars) (off : away cut x) :
      ∃ j < 3,away cut j ∧ Walk (pad cap f) cut x j := by
    obtain ⟨t,ht,here⟩ := name_owner (CNF.mem_distinctVars.mp active)
    let A := place t 0
    let B := place t 2
    let C := place t 8
    have pair (a b : Nat) (h : a ≠ b) : place t a ≠ place t b := fun eq => h (place_inj (tag_legal ht) eq)
    have choice := three_choices cut (a := A) (b := B) (c := C)
      (pair 0 2 (by decide)) (pair 0 8 (by decide)) (pair 2 8 (by decide))
    obtain ⟨p,hp,live⟩ : ∃ p ∈ ports t,away cut p := by
      rcases choice with h | h | h
      · exact ⟨A,exposed_port (.inl rfl),h⟩
      · exact ⟨B,exposed_port (.inr (.inl rfl)),h⟩
      · exact ⟨C,exposed_port (.inr (.inr rfl)),h⟩
    obtain ⟨j,jSmall,jLive,walk⟩ := portToShared ht hp live
    exact ⟨j,jSmall,jLive,(atBlock ht here (ports_subset _ hp) off live).trans walk⟩
  obtain ⟨a,ha,aLive,p⟩ := toShared hu uLive
  obtain ⟨b,hb,bLive,q⟩ := toShared hv vLive
  exact p.trans ((sharedToShared cut ha hb aLive bLive).trans (reverseWalk q))

theorem pad_connected_two (cap : Nat) (f : CNF Nat) :
    ThreeBoundaryNeutral.connectedAfterTwo (pad cap f) := by
  intro cut _ _ _ u hu v hv offU offV
  exact pad_walk cut hu hv offU offV

theorem pad_connected_one (cap : Nat) (f : CNF Nat) :
    OneTerminalBatch.TwoBoundaryNeutral.connectedAway (pad cap f) := by
  intro cut _ u hu v hv hU hV
  have path := pad_walk (cut,cut) hu hv ⟨hU,hU⟩ ⟨hV,hV⟩
  clear hu hv hU hV
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨e.1.1,e.2.1.1,e.2.2⟩

theorem pad_large (cap : Nat) (f : CNF Nat) : cap+2 < (pad cap f).numVars := by
  let mark (v : Nat) := label (spare v) 3
  have inj : Function.Injective mark := by
    intro a b same
    simp [mark,label,spare] at same
    omega
  have grows : (Finset.range (cap+3)).image mark ⊆ (pad cap f).distinctVars.toFinset := by
    intro x seen
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp seen
    have blockOn : (spare s,0) ∈ tags cap f := tags_mem.mpr
      ⟨spare_connector (Finset.mem_range.mp hs),by change 0 < 3; decide⟩
    have inBlock : mark s ∈ scope (spare s,0) :=
      ports_subset _ (show label (spare s) 3 ∈ ports (spare s,0) by simp [ports,slots])
    exact List.mem_toFinset.mpr (scope_active blockOn inBlock)
  have lower := Finset.card_le_card grows
  rw [Finset.card_image_of_injective _ inj,Finset.card_range,
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars _),CNF.length_distinctVars] at lower
  omega

theorem one_boundary_fixed (cap : Nat) (f : CNF Nat) : OneTerminalBatch.run cap (pad cap f) = pad cap f :=
  OneTerminalBatch.TwoBoundaryNeutral.connected_fixed (by have := pad_large cap f; omega) (pad_connected_one cap f)

theorem two_boundary_fixed (cap : Nat) (f : CNF Nat) : FreeBatch.run cap (pad cap f) = pad cap f := by
  rw [FreeBatch.run,ThreeBoundaryNeutral.connected_declines (pad_large cap f) (pad_connected_two cap f)]
  simp [outsideRows,touches]

end CanonicalResidual.TwoTerminal.ThreeBoundaryPadding
