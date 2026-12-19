import ResidualProbeSharedSeedPairCoverDemandIntersectionInterfacePortfolio

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples

open TwinQuotient (WeightedQuery)
open CoverEliminate.SharedDemand.Intersection
open CoverEliminate.SharedDemand.Intersection.Scheduled

def edges : Edges :=
  [(2,0),(3,1),(12,0),(13,1),(22,0),(23,1),(14,16),(23,27),(22,23),(6,7),(23,24),(12,14),
    (24,25),(16,17),(3,7),(5,7),(25,27),(2,5),(12,13),(26,27),(24,26),(15,17),(2,3),(4,5),
    (22,26),(22,25),(3,4),(13,17),(2,6),(4,6),(13,14),(22,24),(2,4),(12,15),(14,15),(12,16)]

def query (limit : Nat) : WeightedQuery :=
  ((edges,(vertices edges).map (fun x => (x,1))),limit)

def plan : CoverSeparator.Plan :=
  (([16,12,15,14,4,2,24,22,13,6,17,3,25,26,5,27,7,23,1,0],edges),[])

private def tagged : Edges := edges.map (fun e => (2*e.1,2*e.2))

def scopes : Scope.Scopes :=
  [[32],[24],[30],[28],[8],[4],[48],[44],[26],[12],[34],[6],[50],[52],[10],[54],[14],[46],[2],[0]] ++
    tagged.map (fun e => [e.1,e.2])

def orderedPivots : List Nat :=
  [52,50,54,46,44,48,10,12,14,6,4,8,30,32,34,24,26,28,0,2]

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option Elab.async false

private def spanTraces : List (Nat × (Nat × Edges)) :=
  [(0,(2,[(6,2),(26,2),(46,2),(14,6),(4,6),(8,6),(24,26),(34,26),(28,26),
      (54,46),(44,46),(48,46),(12,14),(10,14),(30,24),(32,24),(50,54),(52,54)])),
    (2,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (30,24),(32,24),(46,44),(52,44),(50,44),(48,44),(14,10),(34,26),(54,46)])),
    (46,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (30,24),(32,24),(52,44),(50,44),(48,44),(14,10),(2,6),(34,26),(54,52)])),
    (14,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (30,24),(32,24),(46,44),(52,44),(50,44),(48,44),(2,6),(34,26),(54,46)])),
    (54,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (30,24),(32,24),(46,44),(52,44),(50,44),(48,44),(14,10),(2,6),(34,26)])),
    (10,(0,[(4,0),(24,0),(44,0),(6,4),(12,4),(8,4),(28,24),(26,24),(30,24),
      (32,24),(46,44),(52,44),(50,44),(48,44),(2,6),(14,6),(34,26),(54,46)])),
    (52,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (30,24),(32,24),(46,44),(50,44),(48,44),(14,10),(2,6),(34,26),(54,46)])),
    (50,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (30,24),(32,24),(46,44),(52,44),(48,44),(14,10),(2,6),(34,26),(54,46)])),
    (6,(0,[(4,0),(24,0),(44,0),(10,4),(12,4),(8,4),(28,24),(26,24),(30,24),
      (32,24),(46,44),(52,44),(50,44),(48,44),(14,10),(2,26),(34,26),(54,46)])),
    (34,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (30,24),(32,24),(46,44),(52,44),(50,44),(48,44),(14,10),(2,6),(54,46)])),
    (12,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(8,4),(28,24),(26,24),(30,24),
      (32,24),(46,44),(52,44),(50,44),(48,44),(14,10),(2,6),(34,26),(54,46)])),
    (26,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(30,24),
      (32,24),(46,44),(52,44),(50,44),(48,44),(14,10),(2,6),(34,30),(54,46)])),
    (44,(0,[(4,0),(24,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),(30,24),
      (32,24),(14,10),(2,6),(34,26),(46,2),(54,46),(48,46),(50,54),(52,54)])),
    (48,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (30,24),(32,24),(46,44),(52,44),(50,44),(14,10),(2,6),(34,26),(54,46)])),
    (4,(0,[(24,0),(44,0),(28,24),(26,24),(30,24),(32,24),(46,44),(52,44),(50,44),
      (48,44),(2,26),(34,26),(54,46),(6,2),(14,6),(8,6),(12,14),(10,14)])),
    (8,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(28,24),(26,24),(30,24),
      (32,24),(46,44),(52,44),(50,44),(48,44),(14,10),(2,6),(34,26),(54,46)])),
    (28,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(26,24),(30,24),
      (32,24),(46,44),(52,44),(50,44),(48,44),(14,10),(2,6),(34,26),(54,46)])),
    (30,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (32,24),(46,44),(52,44),(50,44),(48,44),(14,10),(2,6),(34,26),(54,46)])),
    (24,(0,[(4,0),(44,0),(10,4),(6,4),(12,4),(8,4),(46,44),(52,44),(50,44),
      (48,44),(14,10),(2,6),(54,46),(26,2),(34,26),(28,26),(32,34),(30,34)])),
    (32,(0,[(4,0),(24,0),(44,0),(10,4),(6,4),(12,4),(8,4),(28,24),(26,24),
      (30,24),(46,44),(52,44),(50,44),(48,44),(14,10),(2,6),(34,26),(54,46)]))]

private def surviving (v : Nat) : Edges := tagged.filter fun e => e.1 != v && e.2 != v

private theorem surviving_support (v : Nat) :
    surviving v ⊆ Blocks.supportEdges (Held.projected [v] scopes) := by
  intro e he
  obtain ⟨x,y⟩ := e
  obtain ⟨used,away⟩ := List.mem_filter.mp he
  obtain ⟨hx,hy⟩ : x ≠ v ∧ y ≠ v := by simpa using away
  have row : [x,y] ∈ scopes :=
    List.mem_append_right _ (List.mem_map_of_mem (f := fun e : Nat × Nat => [e.1,e.2]) used)
  have proj : [x,y] ∈ Held.projected [v] scopes := by
    simpa [Held.projected,Held.privateOf,hx,hy] using
      (List.mem_map_of_mem (f := Held.privateOf [v]) row)
  exact List.mem_flatMap.mpr ⟨[x,y],proj,by simp [Blocks.star]⟩

private def stepTrace (seen : List Nat) (steps : Edges) : List Nat :=
  steps.foldl (fun old e => e.1 :: old) seen

private def checkTrace (g : Edges) (seen : List Nat) : Edges → Bool
  | [] => true
  | (x,y)::more => seen.contains y &&
      ((g.contains (y,x) || g.contains (x,y)) && checkTrace g (x::seen) more)

private theorem checkTrace_valid {g : Edges} {seen : List Nat} {steps : Edges}
    (already : SeparatorWitness.Tied g seen) (cert : checkTrace g seen steps = true) :
    SeparatorWitness.Tied g (stepTrace seen steps) := by
  induction steps generalizing seen with
  | nil => exact already
  | cons entry tail ih =>
    obtain ⟨x,y⟩ := entry
    simp only [checkTrace,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem] at cert
    exact ih (.attach already ⟨y,cert.1,cert.2.1⟩) cert.2.2

def keptRows (v : Nat) : Scope.Scopes :=
  scopes.filter fun r => !(Held.privateOf [v] r).isEmpty

private def findSpan (v : Nat) : Option (Nat × Edges) :=
  (spanTraces.find? (fun c => c.1 == v)).map Prod.snd

private def checkSpan (v : Nat) : Bool :=
  match findSpan v with
  | none => false
  | some (seed,steps) =>
    let seen := stepTrace [seed] steps
    let names := Scope.names (Held.projected [v] scopes)
    checkTrace (surviving v) [seed] steps &&
      (seen.all names.contains && names.all seen.contains)

theorem span_valid {v : Nat} (tested : checkSpan v = true) :
    ∃ seen, SeparatorWitness.Tied (Blocks.supportEdges (Held.projected [v] scopes)) seen ∧
      seen ⊆ Scope.names (Held.projected [v] scopes) ∧
      Scope.names (Held.projected [v] scopes) ⊆ seen := by
  cases h : findSpan v with
  | none => simp [checkSpan,h] at tested
  | some data =>
    obtain ⟨seed,steps⟩ := data
    simp only [checkSpan,h,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at tested
    exact ⟨_,(checkTrace_valid (.single seed) tested.1).mono (surviving_support v),
      fun x hx => tested.2.1 x hx,fun x hx => tested.2.2 x hx⟩

def singleCheck (v : Nat) : Bool :=
  checkSpan v && decide (Held.repair [v] 3 (keptRows v) = none)


end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples
