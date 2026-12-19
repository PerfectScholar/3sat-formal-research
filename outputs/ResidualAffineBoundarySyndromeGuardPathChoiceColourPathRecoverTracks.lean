import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathRecoverEdges

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery

open Cslib.Logic.PL
open ColourApexFold (Edge)

set_option maxHeartbeats 1350000
set_option maxRecDepth 4450

def tag (v : Nat) : Nat := (Nat.unpair v).1
def code (v : Nat) : Nat := (Nat.unpair v).2
def coordinates (v : Nat) : Nat × Nat := Nat.unpair (code v)

def chainAt (e : Edge) : Option (Nat × Nat) :=
  let p := coordinates e.1
  if tag e.1 == 2 && e.2 == node p.1 (p.2+1) then some p else none

def chainPositions (es : List Edge) : List (Nat × Nat) := es.filterMap chainAt

def starts (cs : List (Nat × Nat)) : List Nat :=
  cs.filterMap (fun p => if p.2 == 0 then some p.1 else none)

def decodePort (v : Nat) : Option Signal :=
  if tag v == 0 then
    if code v == 1 then some (none,false)
    else if code v == 2 then some (none,true)
    else none
  else if tag v == 1 then some (some (coordinates v).1,(coordinates v).2 == 1)
  else none

def readSpoke (cs : List (Nat × Nat)) (r : Nat) (e : Edge) : Option Signal :=
  let p := coordinates e.1
  if tag e.1 == 2 && p.1 == r && p.2 != 0 && cs.contains p then decodePort e.2 else none

def readSignals (es : List Edge) (cs : List (Nat × Nat)) (r : Nat) : List Signal :=
  es.filterMap (readSpoke cs r)

@[simp] private theorem tagged_pole (i : Nat) : tag (pole i) = 0 := by simp [pole,tag]
@[simp] private theorem tagged_rail (i : Nat) (s : Bool) : tag (rail i s) = 1 := by simp [rail,tag]
@[simp] private theorem tagged_node (r i : Nat) : tag (node r i) = 2 := by simp [node,tag]
@[simp] private theorem coords_node (r i : Nat) : coordinates (node r i) = (r,i) := by
  simp [coordinates,code,node]

private theorem port_tag (s : Signal) : tag (port s) ≠ 2 := by
  obtain ⟨v,b⟩ := s
  cases v <;> simp [port]

private theorem not_node_of_tag {v : Nat} (h : tag v ≠ 2) (r i : Nat) : v ≠ node r i := by
  intro eq
  exact h (by rw [eq,tagged_node])

theorem decode_port_exact (s : Signal) : decodePort (port s) = some s := by
  obtain ⟨k,b⟩ := s
  cases k <;> cases b <;> simp [decodePort,port,coordinates,code,pole,rail,tag]

private theorem decode_node (r i : Nat) : decodePort (node r i) = none := by simp [decodePort]

private theorem chain_nonnode (e : Edge) (h : tag e.1 ≠ 2) : chainAt e = none := by
  simp [chainAt,h]

private theorem chain_steps (r i : Nat) : chainAt (node r i,node r (i+1)) = some (r,i) := by
  simp [chainAt]

private theorem chain_leaves {v : Nat} (h : tag v ≠ 2) (r i : Nat) :
    chainAt (node r i,v) = none := by
  simp [chainAt,not_node_of_tag h]

private theorem coordinates_track (t : Track) (r : Nat) :
    (trackEdges r t).filterMap chainAt =
      (List.range ((signals t).length+1)).map (fun i => (r,i)) := by
  have walk : (line r (signals t)).filterMap chainAt = (List.range ((signals t).length+1)).map (fun i => (r,i)) := by
    simp [line,List.filterMap_map,chain_steps]
  have side : (spokes r (signals t)).filterMap chainAt = [] := by
    simp [spokes,List.filterMap_map,chain_leaves (port_tag _)]
  have ends : (terminals r (signals t)).filterMap chainAt = [] := by
    simp [terminals,chain_leaves (v := pole 1) (by simp),chain_leaves (v := pole 2) (by simp)]
  simp only [trackEdges,List.filterMap_append,walk,side,ends,List.append_nil]

theorem positions_exact (bs : Bank) :
    chainPositions (edges bs) =
      bs.zipIdx.flatMap (fun p => (List.range ((signals p.1).length+1)).map (fun i => (p.2,i))) := by
  have clearTriangle : triangle.filterMap chainAt = [] := by simp [triangle,chainAt]
  have clearRails (x : Nat) : (rails x).filterMap chainAt = [] := by simp [rails,chainAt]
  simp [chainPositions,edges,List.filterMap_append,List.filterMap_flatMap,clearTriangle,clearRails,coordinates_track]

private theorem unique_at {bs : Bank} {a b : Track} {r : Nat}
    (one : (a,r) ∈ bs.zipIdx) (two : (b,r) ∈ bs.zipIdx) : a = b :=
  Option.some.inj ((List.mem_zipIdx_iff_getElem?.mp one).symm.trans (List.mem_zipIdx_iff_getElem?.mp two))

theorem position_exact {bs : Bank} {t : Track} {r : Nat} (indexed : (t,r) ∈ bs.zipIdx) (i : Nat) :
    (r,i) ∈ chainPositions (edges bs) ↔ i < (signals t).length+1 := by
  rw [positions_exact]
  constructor
  · intro used
    obtain ⟨⟨s,k⟩,inZip,part⟩ := List.mem_flatMap.mp used
    obtain ⟨j,linear,eq⟩ := List.mem_map.mp part
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have same := unique_at indexed inZip
    exact same.symm ▸ List.mem_range.mp linear
  · intro bound
    exact List.mem_flatMap.mpr ⟨(t,r),indexed,List.mem_map_of_mem (List.mem_range.mpr bound)⟩

theorem starts_exact (bs : Bank) : starts (chainPositions (edges bs)) = bs.zipIdx.map Prod.snd := by
  have containsStart (p : Track × Nat) :
      ((List.range ((signals p.1).length+1)).map (fun i => (p.2,i))).filterMap
        (fun q => if q.2 == 0 then some q.1 else none) = [p.2] := by
    simp [List.range_succ_eq_map,List.filterMap_map]
  simp only [starts,positions_exact,List.filterMap_flatMap,containsStart]
  exact List.map_eq_flatMap.symm

private theorem read_line (cs : List (Nat × Nat)) (r k : Nat) (ss : List Signal) :
    (line k ss).filterMap (readSpoke cs r) = [] := by
  have no (i : Nat) : readSpoke cs r (node k i,node k (i+1)) = none := by
    simp [readSpoke,decode_node]
  simp [line,List.filterMap_map,no]

private theorem read_terminals {bs : Bank} {t : Track} {k : Nat} (indexed : (t,k) ∈ bs.zipIdx) (r : Nat) :
    (terminals k (signals t)).filterMap (readSpoke (chainPositions (edges bs)) r) = [] := by
  have ending : (k,(signals t).length+1) ∉ chainPositions (edges bs) :=
    fun found => (Nat.lt_irrefl _) ((position_exact indexed _).mp found)
  simp [terminals,readSpoke,ending]

private theorem read_spokes {bs : Bank} {t : Track} {k : Nat} (indexed : (t,k) ∈ bs.zipIdx) (r : Nat) :
    (spokes k (signals t)).filterMap (readSpoke (chainPositions (edges bs)) r) =
      if k = r then signals t else [] := by
  by_cases same : k = r
  · subst r
    unfold spokes
    rw [ite_eq_left rfl,List.filterMap_map]
    have one (p : Signal × Nat) (seen : p ∈ (signals t).zipIdx) :
        readSpoke (chainPositions (edges bs)) k (node k (p.2+1),port p.1) = some p.1 := by
      have size := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp seen)).1
      have found : (k,p.2+1) ∈ chainPositions (edges bs) :=
        (position_exact indexed _).mpr (by omega)
      simp [readSpoke,found,decode_port_exact]
    have eq : ((signals t).zipIdx.filterMap (fun p => readSpoke (chainPositions (edges bs)) k
        (node k (p.2+1),port p.1))) = (signals t).zipIdx.filterMap (fun p => some p.1) :=
      List.filterMap_congr (fun p hp => one p hp)
    simpa only [Function.comp_def,List.filterMap_eq_map',List.zipIdx_map_fst] using eq
  · simp [spokes,List.filterMap_map,Function.comp_def,readSpoke,same]

theorem readSignals_exact {bs : Bank} {t : Track} {r : Nat} (indexed : (t,r) ∈ bs.zipIdx) :
    readSignals (edges bs) (chainPositions (edges bs)) r = signals t := by
  let read := readSpoke (chainPositions (edges bs)) r
  have clearTriangle : triangle.filterMap read = [] := by simp [triangle,read,readSpoke]
  have clearRails (x : Nat) : (rails x).filterMap read = [] := by simp [rails,read,readSpoke]
  have one (p : Track × Nat) (hp : p ∈ bs.zipIdx) :
      (trackEdges p.2 p.1).filterMap read = if p.2 = r then signals p.1 else [] := by
    obtain ⟨s,k⟩ := p
    simp only [trackEdges,List.filterMap_append,read,read_line,read_spokes hp,read_terminals hp,List.nil_append,List.append_nil]
  have sweep (rs : List (Track × Nat)) (sub : rs ⊆ bs.zipIdx) (unique : (rs.map Prod.snd).Nodup) :
      rs.flatMap (fun p => (trackEdges p.2 p.1).filterMap read) =
        if (t,r) ∈ rs then signals t else [] := by
    induction rs with
    | nil => simp
    | cons top tail ih =>
      have topKnown := sub (List.mem_cons_self (a := top) (l := tail))
      obtain ⟨notIn,nodup⟩ := List.nodup_cons.mp unique
      rw [List.flatMap_cons,one top topKnown,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) nodup]
      by_cases same : top.2 = r
      · obtain ⟨other,k⟩ := top
        change k = r at same
        subst k
        have sameTrack := unique_at topKnown indexed
        subst other
        have tailNo : (t,r) ∉ tail := fun how => notIn (List.mem_map_of_mem how)
        simp [tailNo]
      · have diff : (t,r) ≠ top := fun h => same (congrArg Prod.snd h.symm)
        simp [same,diff]
  have unique : (bs.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  change (edges bs).filterMap read = _
  have cleared : (railNames bs).flatMap (fun _ => ([] : List Signal)) = [] := by
    induction (railNames bs) <;> simp_all
  simp only [edges,List.filterMap_append,List.filterMap_flatMap,clearTriangle,clearRails,cleared,List.nil_append]
  simpa [indexed] using sweep bs.zipIdx (fun _ h => h) unique

def rePair (ss : List Signal) : Track :=
  (List.range (ss.length/2)).map (fun i => (ss.getD (2*i) (none,false),ss.getD (2*i+1) (none,false)))

theorem rePair_exact (t : Track) : rePair (signals t) = t := by
  have size : ∀ t : Track,(signals t).length = 2*t.length := signals_length
  have read {i : Nat} (hi : i < t.length) :
      (signals t).getD (2*i) (none,false) = t[i].1 ∧
        (signals t).getD (2*i+1) (none,false) = t[i].2 := by
    induction t generalizing i with
    | nil => simp at hi
    | cons p tail ih =>
      cases i with
      | zero => exact ⟨rfl,rfl⟩
      | succ i =>
        have inside : i < tail.length := by simpa using hi
        have shift₀ : 2*(i+1) = 2*i+2 := by omega
        have shift₁ : 2*(i+1)+1 = (2*i+1)+2 := by omega
        simpa only [signals,List.flatMap_cons,List.cons_append,List.nil_append,shift₀,shift₁,
          List.getD_eq_getElem?_getD,List.getElem?_cons_succ,List.getElem_cons_succ] using ih inside
  unfold rePair
  rw [size,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp only [List.getElem_map,List.getElem_range]
    exact Prod.ext (read hi).1 (read hi).2

def decodeBank (es : List Edge) : Bank :=
  let cs := chainPositions es
  (starts cs).map (fun r => rePair (readSignals es cs r))

theorem decodeBank_exact (bs : Bank) : decodeBank (edges bs) = bs := by
  simp only [decodeBank,starts_exact,List.map_map,Function.comp_def]
  have eq : bs.zipIdx.map (fun p => rePair (readSignals (edges bs) (chainPositions (edges bs)) p.2)) =
      bs.zipIdx.map Prod.fst := by
    apply List.map_congr_left
    rintro ⟨t,r⟩ used
    exact (congrArg rePair (readSignals_exact used)).trans (rePair_exact t)
  exact eq.trans (List.zipIdx_map_fst ..)

def recover (f : CNF Nat) : Bank := decodeBank (recoverEdges f)

theorem recover_exact (bs : Bank) : recover (rawBank bs) = bs := by
  rw [recover,recoverEdges_exact,decodeBank_exact]

def recognizable (f : CNF Nat) : Bool := rawBank (recover f) == f

theorem recognizes_exact (f : CNF Nat) : recognizable f = true ↔ ∃ bank : Bank,rawBank bank = f := by
  constructor
  · intro yes
    exact ⟨recover f,beq_iff_eq.mp yes⟩
  · rintro ⟨bank,rfl⟩
    simp [recognizable,recover_exact]

def attempt (f : CNF Nat) : Option Bool := checked (f,recover f)

theorem attempt_exact {f : CNF Nat} {b : Bool} (hit : attempt f = some b) :
    b = true ↔ f.Satisfiable := checked_exact hit

theorem attempt_bank_exact (bank : Bank) : attempt (rawBank bank) = Symbolic.attempt ([],bank) := by
  simp [attempt,recover_exact,checked_self]

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery
