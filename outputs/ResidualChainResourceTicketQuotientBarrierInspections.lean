import ResidualChainResourceTicketQuotientBarrier
import ResidualChainResourceMatchingOrder

namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Barrier

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open LiveDemand
open Hardness (ticket)

set_option maxHeartbeats 670000

theorem fixed_blocks_full_query {f : CNF Nat} (fixed : LiveDemand.trimmed f = demands f)
    {z : LiveDemand.Entry} (hz : z ∈ (demands f).zipIdx) :
    BinaryDemand.discharge (collisionTable f) (LiveDemand.witnesses (demands f).zipIdx z) z.1 = false := by
  let rows := demands f
  let finished := LiveDemand.final (collisionTable f) rows
  have count : (finished.map Prod.fst).length = rows.length := congrArg List.length fixed
  have same : finished = rows.zipIdx := by
    apply (LiveDemand.run_sublist (collisionTable f) rows.zipIdx rows.zipIdx).eq_of_length
    change finished.length = rows.zipIdx.length
    simpa only [List.length_map,List.length_zipIdx] using count
  have resolved := LiveDemand.final_resolved f rows (show z ∈ finished from same.symm ▸ hz)
  rw [show LiveDemand.final (collisionTable f) rows = rows.zipIdx from same] at resolved
  exact resolved

private theorem witness_at {rows : Demands} {i : Nat} {r : List Nat} {z : LiveDemand.Entry}
    (atRow : rows[i]? = some r) (other : i ≠ z.2) : r ∈ LiveDemand.witnesses rows.zipIdx z := by
  apply List.mem_map.mpr
  exact ⟨(r,i),List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr atRow,bne_iff_ne.mpr other⟩,rfl⟩

private theorem different_row_witness {rows : Demands} {r : List Nat} {z : LiveDemand.Entry}
    (hr : r ∈ rows) (hz : z ∈ rows.zipIdx) (different : r ≠ z.1) : r ∈ LiveDemand.witnesses rows.zipIdx z := by
  obtain ⟨i,atRow⟩ := List.mem_iff_getElem?.mp hr
  apply witness_at atRow
  intro same
  have seen := List.mem_zipIdx_iff_getElem?.mp hz
  rw [same,seen] at atRow
  exact different (Option.some.inj atRow.symm)

theorem prefix_fixed_of_live_fixed {f : CNF Nat} (fixed : LiveDemand.trimmed f = demands f) :
    BinaryDemand.trimmed f = demands f := by
  unfold BinaryDemand.trimmed BinaryDemand.trim
  rw [List.filter_eq_self.mpr ?_,List.zipIdx_map_fst]
  intro z hz
  have pool : (demands f).take z.2 ⊆ LiveDemand.witnesses (demands f).zipIdx z := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
    have earlier := hi.trans_le (List.length_take_le _ _)
    have live := hi.trans_le (List.length_take_le' _ _)
    rw [List.getElem_take]
    exact witness_at (List.getElem?_eq_getElem live) (Nat.ne_of_lt earlier)
  have blocks := fixed_blocks_full_query fixed hz
  have no : BinaryDemand.discharge (collisionTable f) ((demands f).take z.2) z.1 = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    exact Bool.false_ne_true (blocks.symm.trans (LiveDemand.discharge_mono pool yes))
  simp [BinaryDemand.keep,no]

theorem shorter_fixed_of_live_fixed {f : CNF Nat} (fixed : LiveDemand.trimmed f = demands f)
    (width : ∀ r ∈ demands f,r.length ≤ 3) : DemandTrim.trimmed f = demands f := by
  unfold DemandTrim.trimmed DemandTrim.trim
  apply List.filter_eq_self.mpr
  intro r hr
  by_cases deletes : DemandTrim.discharge (collisionTable f) (demands f) r = true
  · obtain ⟨x,hx,y,hy,xShort,yShort,yes⟩ := DemandTrim.discharge_iff.mp deletes
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hr
    have here : (r,i) ∈ (demands f).zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr hi
    have xIn := different_row_witness hx here (fun eq => Nat.ne_of_lt xShort (congrArg List.length eq))
    have yIn := different_row_witness hy here (fun eq => Nat.ne_of_lt yShort (congrArg List.length eq))
    have xWidth : (BinaryDemand.outside r x).length ≤ 2 := by
      have le := List.length_filter_le (fun n => !r.contains n) x
      have bound := width r hr
      change (List.filter (fun n => !r.contains n) x).length ≤ 2
      omega
    have yWidth : (BinaryDemand.outside r y).length ≤ 2 := by
      have le := List.length_filter_le (fun n => !r.contains n) y
      have bound := width r hr
      change (List.filter (fun n => !r.contains n) y).length ≤ 2
      omega
    have no := fixed_blocks_full_query fixed here
    have yesFull := (BinaryDemand.discharge_exact f _ _).mpr fun a model all =>
      DemandTrim.twoCheck_sound yes model (all x xIn xWidth) (all y yIn yWidth)
    exact False.elim (Bool.false_ne_true (no.symm.trans yesFull))
  · simp [deletes]

private theorem offer_of_src {g : CNF Nat} {i : Nat} {r : Clause Nat} (pos : g[i]? = some r)
    {l : Literal Nat} (hit : l ∈ r) : (i,ticket l,true) ∈ offerPool (demands (Hardness.encode g)) := by
  have get : (positiveRows (demands (Hardness.encode g)))[i]? = some ((r.map ticket).reverse.map fun x => (x,true)) := by
    rw [positiveRows,Hardness.demands_encode,List.getElem?_map,List.getElem?_map,pos]
    rfl
  have located := List.mk_mem_zipIdx_iff_getElem?.mpr get
  exact ChoicePair.offer_mem located (List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_map_of_mem hit)))

private theorem wire_forward_at (f : CNF Nat) {i : Nat} (hi : i < (Split.sites f).length) :
    (Split.split f)[f.length+i]? = some (Split.wire true (Split.sites f)[i]) := by
  rw [Split.split,List.getElem?_append_left]
  · rw [List.getElem?_append_right]
    · simp [List.getElem?_map,List.getElem?_eq_getElem hi]
    · simp
  · simpa using Nat.add_lt_add_left hi f.length

private theorem wire_reverse_at (f : CNF Nat) {i : Nat} (hi : i < (Split.sites f).length) :
    (Split.split f)[f.length+(Split.sites f).length+i]? = some (Split.wire false (Split.sites f)[i]) := by
  rw [Split.split,List.getElem?_append_right]
  · simp [List.getElem?_map,List.getElem?_eq_getElem hi]
  · simp

theorem marker_matcher_declines (cap : Nat) (f : CNF Nat) :
    attempt (Split.encode (pad cap f)) (demands (Split.encode (pad cap f))) = none := by
  let g := pad cap f
  let up := ticket (Split.hub 0,true)
  let down := ticket (Split.hub 0,false)
  have atZero : (positive,0) ∈ g.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr rfl
  have atOne : (negative,1) ∈ g.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr rfl
  have first : (0,0) ∈ Split.sites g := Split.site_iff.mpr ⟨_,atZero,by simp [positive]⟩
  have second : (1,0) ∈ Split.sites g := Split.site_iff.mpr ⟨_,atOne,by simp [negative,positive,flip]⟩
  obtain ⟨i,hi,one⟩ := List.mem_iff_getElem.mp first
  obtain ⟨j,hj,two⟩ := List.mem_iff_getElem.mp second
  have other : i ≠ j := by
    intro same
    subst j
    have names := congrArg Prod.fst (one.symm.trans two)
    contradiction
  let a := g.length+(Split.sites g).length+i
  let b := g.length+i
  let c := g.length+(Split.sites g).length+j
  have ra : (Split.split g)[a]? = some (Split.wire false (0,0)) := (wire_reverse_at g hi).trans (congrArg (some ∘ Split.wire false) one)
  have rb : (Split.split g)[b]? = some (Split.wire true (0,0)) := (wire_forward_at g hi).trans (congrArg (some ∘ Split.wire true) one)
  have rc : (Split.split g)[c]? = some (Split.wire false (1,0)) := (wire_reverse_at g hj).trans (congrArg (some ∘ Split.wire false) two)
  have firstOffer : (a,up,true) ∈ offerPool (demands (Split.encode g)) := offer_of_src ra (by simp [Split.wire])
  have secondOffer : (b,down,true) ∈ offerPool (demands (Split.encode g)) := offer_of_src rb (by simp [Split.wire])
  have lastOffer : (c,up,true) ∈ offerPool (demands (Split.encode g)) := offer_of_src rc (by simp [Split.wire])
  have hub := (TicketQuotient.site_live first).1
  have names := CNF.mem_distinctVars.mpr hub
  have ab : clash (collisionTable (Split.encode g)) up down = true :=
    (Hardness.clash_shape _ _ _).mpr ⟨_,names,.inr ⟨rfl,rfl⟩⟩
  have bc : clash (collisionTable (Split.encode g)) down up = true :=
    (Hardness.clash_shape _ _ _).mpr ⟨_,names,.inl ⟨rfl,rfl⟩⟩
  have ac : clash (collisionTable (Split.encode g)) up up = false := by
    apply Bool.eq_false_of_not_eq_true
    intro both
    obtain ⟨v,hv,hit⟩ := (Hardness.clash_shape _ _ _).mp both
    rcases hit with ⟨x,y⟩ | ⟨x,y⟩
    · exact Bool.false_ne_true (congrArg Prod.snd (Hardness.ticket_eq (x.symm.trans y)))
    · exact Bool.false_ne_true (congrArg Prod.snd (Hardness.ticket_eq (y.symm.trans x)))
  have abApart : a ≠ b := by dsimp [a,b]; omega
  have bcApart : b ≠ c := by dsimp [b,c]; omega
  have acApart : a ≠ c := by dsimp [a,c]; omega
  exact inconsistent_classes_decline firstOffer secondOffer lastOffer abApart bcApart acApart ab bc ac

attribute [local irreducible] attempt LiveDemand.trimmed BinaryDemand.trimmed DemandTrim.trimmed in
theorem ticket_inspections_decline {cap : Nat} {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    LiveDemand.inspect (Split.encode (pad cap f)) = none ∧ BinaryDemand.inspect (Split.encode (pad cap f)) = none ∧
      DemandTrim.inspect (Split.encode (pad cap f)) = none ∧ Lifting.inspect (Split.encode (pad cap f)) = none := by
  let g := pad cap f
  let raw := Split.encode g
  have still : LiveDemand.trimmed raw = demands raw := Split.encode_fixed g (pad_width cap well)
  have prefixes := prefix_fixed_of_live_fixed still
  have small : ∀ r ∈ demands raw,r.length ≤ 3 := fun _ hr =>
    (Split.encode_menus _ (pad_width cap well) hr).elim (fun e => e.le) (fun e => e.trans_le (by decide))
  have shorter := shorter_fixed_of_live_fixed still small
  have none : attempt raw (demands raw) = none := marker_matcher_declines cap f
  exact ⟨by rw [LiveDemand.inspect,still,none]; rfl,
    by rw [BinaryDemand.inspect,prefixes,none]; rfl,
    by rw [DemandTrim.inspect,shorter,none]; rfl,
    by change Lifting.inspect raw = Option.none; rw [Lifting.inspect,none]; rfl⟩

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Barrier
