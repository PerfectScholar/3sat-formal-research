import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathSymbolicControls

/-! The shared signed rails of a paired palette bank can be realized by graph edges. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph Edge Proper adjacent_iff)
open ColourApexFold.SquareParityPadding (Scoped Loopless)
open Cofactor (Assignment)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def pole (i : Nat) : Nat := Nat.pair 0 i
def rail (x : Nat) (s : Bool) : Nat := Nat.pair 1 (Nat.pair x (if s then 1 else 0))
def node (r i : Nat) : Nat := Nat.pair 2 (Nat.pair r i)

def port (s : Signal) : Nat :=
  s.1.elim (pole (if s.2 then 2 else 1)) (fun x => rail x s.2)

def signals (t : Track) : List Signal := t.flatMap (fun p => [p.1,p.2])

def railNames (bs : Bank) : List Nat := ((bs.flatMap signals).flatMap fun s => s.1.toList).dedup

def triangle : List Edge := [(pole 0,pole 1),(pole 1,pole 2),(pole 2,pole 0)]

def rails (x : Nat) : List Edge :=
  [(rail x true,rail x false),(rail x true,pole 0),(rail x false,pole 0)]

def line (r : Nat) (ss : List Signal) : List Edge :=
  (List.range (ss.length+1)).map (fun i => (node r i,node r (i+1)))

def spokes (r : Nat) (ss : List Signal) : List Edge :=
  ss.zipIdx.map (fun p => (node r (p.2+1),port p.1))

def terminals (r : Nat) (ss : List Signal) : List Edge :=
  [(node r 0,pole 1),(node r 0,pole 2),(node r (ss.length+1),pole 1),(node r (ss.length+1),pole 2)]

def trackEdges (r : Nat) (t : Track) : List Edge :=
  let ss := signals t
  line r ss ++ spokes r ss ++ terminals r ss

def edges (bs : Bank) : List Edge :=
  triangle ++ (railNames bs).flatMap rails ++ bs.zipIdx.flatMap (fun p => trackEdges p.2 p.1)

def graph (bs : Bank) : Graph :=
  let es := edges bs
  (es.flatMap (fun e => [e.1,e.2]),es)

theorem scope (bs : Bank) : Scoped (graph bs) := by
  intro e h
  exact ⟨List.mem_flatMap.mpr ⟨e,h,by simp⟩,List.mem_flatMap.mpr ⟨e,h,by simp⟩⟩

theorem point_in_graph (bs : Bank) : pole 0 ∈ (graph bs).1 := by
  have e : (pole 0,pole 1) ∈ (graph bs).2 := by simp [graph,edges,triangle]
  exact (scope bs _ e).1

private theorem node_index {r i j : Nat} (h : node r i = node r j) : i = j := by
  have link := congrArg (fun n => (Nat.unpair (Nat.unpair n).2).2) h
  simpa only [node,Nat.unpair_pair] using link

private theorem different_kind (x y i j : Nat) (ne : x ≠ y) :
    Nat.pair x i ≠ Nat.pair y j := by
  intro h
  exact ne (by simpa only [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).1) h)

private theorem different_terminal (r i c : Nat) : node r i ≠ pole c :=
  different_kind 2 0 (Nat.pair r i) c (by decide)

private theorem different_rail (x : Nat) (s : Bool) (c : Nat) : rail x s ≠ pole c :=
  different_kind 1 0 (Nat.pair x (if s then 1 else 0)) c (by decide)

theorem no_loop (bs : Bank) : Loopless (graph bs) := by
  intro e present
  change e ∈ edges bs at present
  simp only [edges,List.mem_append,List.mem_flatMap] at present
  rcases present with (base | ⟨x,_,wire⟩) | ⟨⟨t,r⟩,_,inside⟩
  · simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at base
    rcases base with rfl | rfl | rfl <;> decide
  · simp only [rails,List.mem_cons,List.not_mem_nil,or_false] at wire
    rcases wire with rfl | rfl | rfl
    · intro h
      have bit := congrArg (fun n => (Nat.unpair (Nat.unpair n).2).2) h
      simp [rail,Nat.unpair_pair] at bit
    · exact different_rail x true 0
    · exact different_rail x false 0
  · simp only [trackEdges,List.mem_append] at inside
    rcases inside with (walk | lead) | joint
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp walk
      exact fun h => (Nat.ne_of_lt (Nat.lt_succ_self i)) (node_index h)
    · obtain ⟨⟨s,i⟩,_,rfl⟩ := List.mem_map.mp lead
      obtain ⟨o,b⟩ := s
      cases o
      · exact different_kind 2 0 _ _ (by decide)
      · exact different_kind 2 1 _ _ (by decide)
    · simp only [terminals,List.mem_cons,List.not_mem_nil,or_false] at joint
      rcases joint with rfl | rfl | rfl | rfl
      · exact different_terminal r 0 1
      · exact different_terminal r 0 2
      · exact different_terminal r ((signals t).length+1) 1
      · exact different_terminal r ((signals t).length+1) 2

theorem proper_edges (bs : Bank) (a : Nat → Color) :
    Proper (graph bs) a ↔ ∀ e ∈ edges bs,a e.1 ≠ a e.2 := by
  constructor
  · intro good e eh
    exact good _ (scope bs _ eh).1 _ (scope bs _ eh).2 (adjacent_iff.mpr (Or.inl eh))
  · intro good x _ y _ edge
    exact (adjacent_iff.mp edge).elim (fun h => good _ h) (fun h => (good _ h).symm)

theorem variable_present {bs : Bank} {t : Track} (ht : t ∈ bs) {s : Signal} (hs : s ∈ signals t) {v : Nat}
    (hv : s.1 = some v) : v ∈ railNames bs := by
  apply List.mem_dedup.mpr
  exact List.mem_flatMap.mpr ⟨s,List.mem_flatMap.mpr ⟨t,ht,hs⟩,by simp [hv]⟩

theorem rail_live {bs : Bank} {x : Nat} (hx : x ∈ railNames bs) (s : Bool) :
    rail x s ∈ (graph bs).1 := by
  have e : (rail x s,pole 0) ∈ edges bs :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x,hx,by cases s <;> simp [rails]⟩))
  exact (scope bs _ e).1

theorem pole_live (bs : Bank) (c : Color) : pole c.val ∈ (graph bs).1 := by
  fin_cases c
  · exact point_in_graph bs
  · exact (scope bs (pole 0,pole 1) (by simp [graph,edges,triangle])).2
  · exact (scope bs (pole 1,pole 2) (by simp [graph,edges,triangle])).2

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization
