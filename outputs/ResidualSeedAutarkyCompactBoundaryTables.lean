import ResidualSeedAutarkyCompactBoundaryReplay
import ResidualProbeSharedSeedPairCoverEliminateHeldOrderNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables

open Cslib.Logic.PL
open TwoTerminal (Names localRows)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover
open CoverEliminate (Table read tableOf tableOf_read)
open Paired.RegionalProjection (SlicesExact)

set_option maxRecDepth 23000
set_option maxHeartbeats 6400000

abbrev Word := Names × Bool × Names
abbrev Tile := Names × Names × List Word

def pins (p key : Names) : Clause Nat := p.map fun v => (v,key.contains v)

def feasible (db : List GuardImplicationTable.Oracle) (pinset : Clause Nat) : Bool :=
  db.any fun t => ProjectedPins.Shared.check t pinset

def regionWord (db : List GuardImplicationTable.Oracle) (s p key : Names) : Word :=
  let fixed := pins p key
  (key,feasible db fixed,s.filter fun v => feasible db ((v,true) :: fixed))

def regionTile (p s : Names) (bs : List (CNF Nat)) : Tile :=
  let db := bs.map GuardImplicationTable.build
  (p,s,(Pendant.alternatives 3 p).map (regionWord db s p))

def region (q : Query) (s : Names) : Option Tile :=
  let f := localRows q.1 s
  let p := Symbolic.scope f q.2
  if p.length ≤ 3 then (Replay.slices f).map (regionTile p s) else none

def clauseNames (r : Clause Nat) : Names := (r.map Prod.fst).dedup

def clauseTile (r : Clause Nat) : Tile :=
  let p := clauseNames r
  (p,[],(Pendant.alternatives 3 p).map fun key => (key,r.eval key.contains,[]))

def carrier (v : Nat) : Tile := ([v],[],[([],true,[]),([v],true,[])])

def price (p s : Names) (v : Nat) (w : Word) : Nat :=
  if w.2.1 && (if p.contains v then w.1.contains v else if s.contains v then w.2.2.contains v else true)
  then 0 else 1

def table (v : Nat) (t : Tile) : Table := (t.1,t.2.2.map fun w => (w.1,price t.1 t.2.1 v w))

private theorem feasible_exact {f : CNF Nat} {bs : List (CNF Nat)}
    (law : SlicesExact f bs) (fixed : Clause Nat) :
    feasible (bs.map GuardImplicationTable.build) fixed = true ↔
      ∃ a : Nat → Bool,f.eval a = true ∧ ∀ l ∈ fixed,a l.1 = l.2 := by
  rw [feasible,List.any_eq_true]
  constructor
  · rintro ⟨b,hb,yes⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hb
    obtain ⟨a,model,pins⟩ := (ImplicationCover.check_model ((ClauseMinimum.narrow_exact g).mp (law.1 g hg)) fixed).mp yes
    exact ⟨a,(law.2 a).mpr ⟨g,hg,model⟩,pins⟩
  · rintro ⟨a,model,pins⟩
    obtain ⟨g,hg,same⟩ := (law.2 a).mp model
    exact ⟨_,List.mem_map_of_mem hg,
      (ImplicationCover.check_model ((ClauseMinimum.narrow_exact g).mp (law.1 g hg)) fixed).mpr ⟨a,same,pins⟩⟩

private theorem pins_exact (p picked : Names) (a : Nat → Bool) :
    (∀ l ∈ pins p (CoverEliminate.project p picked),a l.1 = l.2) ↔ ∀ v ∈ p,a v = picked.contains v := by
  simp only [pins,List.forall_mem_map]
  apply forall_congr'
  intro v
  apply forall_congr'
  intro hv
  have membership : (CoverEliminate.project p picked).contains v = picked.contains v := by simp [CoverEliminate.project,hv]
  rw [membership]

private theorem local_fit {q : Query} {s : Names} (hs : s ∈ regions q)
    {bs : List (CNF Nat)} (law : SlicesExact (localRows q.1 s) bs) (picked : Names) :
    let p := Symbolic.scope (localRows q.1 s) q.2
    let w := regionWord (bs.map GuardImplicationTable.build) s p (CoverEliminate.project p picked)
    (w.2.1 = true ↔ ∃ a : Nat → Bool,Fits (localRows q.1 s) q.2 picked.contains a) ∧
      (∀ v ∈ s,w.2.2.contains v = true ↔
        ∃ a : Nat → Bool,Fits (localRows q.1 s) q.2 picked.contains a ∧ a v = true) := by
  let f := localRows q.1 s
  let p := Symbolic.scope f q.2
  have baseProjection : (∃ a : Nat → Bool,f.eval a = true ∧ ∀ v ∈ p,a v = picked.contains v) ↔
      ∃ a : Nat → Bool,Fits f q.2 picked.contains a := Symbolic.scope_exact f q.2 picked.contains
  let db := bs.map GuardImplicationTable.build
  refine ⟨?_,?_⟩
  · change feasible db (pins p (CoverEliminate.project p picked)) = true ↔ _
    rw [feasible_exact law]
    exact (exists_congr fun a => and_congr_right fun _ => pins_exact p picked a).trans baseProjection
  · intro v hv
    change (s.filter (fun v => feasible db ((v,true) :: pins p (CoverEliminate.project p picked)))).contains v = true ↔ _
    have off := excludes hs hv
    have ask : (∃ a : Nat → Bool,f.eval a = true ∧
      (∀ t ∈ p,a t = picked.contains t) ∧ a v = true) ↔
        ∃ a : Nat → Bool,Fits f q.2 picked.contains a ∧ a v = true := by
      constructor
      · rintro ⟨a,model,local_,one⟩
        let m (x : Nat) := if x ∈ q.2 then picked.contains x else a x
        refine ⟨m,⟨?_,fun x hx => ite_eq_left hx⟩,by simpa only [m,ite_eq_right off] using one⟩
        rw [CNF.eval_congr (show ∀ x ∈ f.vars,m x = a x from ?_)]
        · exact model
        · intro x hx
          by_cases boundary : x ∈ q.2
          · have inP : x ∈ p := List.mem_filter.mpr
              ⟨CNF.mem_distinctVars.mpr hx,List.contains_iff_mem.mpr boundary⟩
            exact (ite_eq_left boundary).trans (local_ x inP).symm
          · exact ite_eq_right boundary
      · rintro ⟨a,⟨model,agreement⟩,one⟩
        exact ⟨a,model,fun x hx => agreement x (List.contains_iff_mem.mp (List.mem_filter.mp hx).2),one⟩
    rw [List.contains_iff_mem,List.mem_filter,and_iff_right hv,feasible_exact law]
    simpa only [List.forall_mem_cons,pins_exact] using
      (Iff.trans (exists_congr fun a => and_congr_right fun _ => and_comm) ask)

private theorem region_read {q : Query} {s : Names} {t : Tile} (hs : s ∈ regions q)
    (ready : region q s = some t) (picked : Names) (v : Nat) :
    read picked (table v t) = 0 ↔
      (v ∈ Symbolic.scope (localRows q.1 s) q.2 → v ∈ picked) ∧
      ∃ a : Nat → Bool,Fits (localRows q.1 s) q.2 picked.contains a ∧ (v ∈ s → a v = true) := by
  let f := localRows q.1 s
  let p := Symbolic.scope f q.2
  change (if p.length ≤ 3 then (Replay.slices f).map (regionTile p s) else none) = some t at ready
  split at ready
  · rename_i small
    obtain ⟨bs,solved,rfl⟩ := Option.map_eq_some_iff.mp ready
    let db := bs.map GuardImplicationTable.build
    have tbl : table v (regionTile p s bs) =
        tableOf 3 p (fun key => price p s v (regionWord db s p key)) := by
      simp only [table,regionTile,tableOf,db,List.map_map,Function.comp_def,regionWord]
    rw [tbl,tableOf_read small]
    have law := (Replay.slices_exact solved).1
    have tests := local_fit hs law picked
    let word := regionWord db s p (CoverEliminate.project p picked)
    change price p s v word = 0 ↔ _
    have checked : price p s v word = 0 ↔
        (v ∈ p → v ∈ picked) ∧
          word.2.1 = true ∧ (v ∈ s → word.2.2.contains v = true) := by
      have separate : v ∈ s → v ∉ p := fun h hp => excludes hs h (List.contains_iff_mem.mp (List.mem_filter.mp hp).2)
      have key : word.1 = CoverEliminate.project p picked := rfl
      by_cases boundary : v ∈ p
      · have out : v ∉ s := fun hs => separate hs boundary
        simp [price,key,CoverEliminate.project,boundary,out,and_comm]
      · by_cases inside : v ∈ s <;> simp [price,boundary,inside]
    rw [checked]
    apply and_congr_right
    intro _
    by_cases here : v ∈ s
    · simp only [here,true_implies]
      constructor
      · exact fun h => (tests.2 v here).mp h.2
      · rintro ⟨a,fit,on⟩
        exact ⟨tests.1.mpr ⟨a,fit⟩,(tests.2 v here).mpr ⟨a,fit,on⟩⟩
    · simpa only [here,false_implies,and_true] using tests.1
  · contradiction

private theorem clause_read {r : Clause Nat} (fit : (clauseNames r).length ≤ 3) (picked : Names) (v : Nat) :
    read picked (table v (clauseTile r)) = 0 ↔
      r.eval picked.contains = true ∧ (v ∈ clauseNames r → v ∈ picked) := by
  let p := clauseNames r
  have tbl : table v (clauseTile r) = tableOf 3 p (fun key => price p [] v (key,r.eval key.contains,[])) := by
    simp only [clauseTile,table,tableOf,p,List.map_map,Function.comp_def]
  rw [tbl,tableOf_read fit]
  have agrees : r.eval (CoverEliminate.project p picked).contains = r.eval picked.contains := by
    apply Clause.eval_congr
    intro lit hl
    have hp : lit.1 ∈ p := List.mem_dedup.mpr (List.mem_map_of_mem hl)
    simp [CoverEliminate.project,hp]
  rw [agrees]
  by_cases here : v ∈ p <;> simp [p,price,CoverEliminate.project,here] at *

private theorem carrier_read (u : Nat) (picked : Names) (v : Nat) :
    read picked (table v (carrier u)) = 0 ↔ (v = u → v ∈ picked) := by
  by_cases inList : u ∈ picked <;> by_cases query : v = u <;>
    simp [CoverEliminate.read,table,carrier,price,CoverEliminate.project,CoverEliminate.lookup,inList,query]

def assembled (q : Query) (boxes : List Tile) : List Tile :=
  (q.2.map carrier) ++ ((guard q).map clauseTile) ++ boxes

def network (boxes : List Tile) (v : Nat) : CoverEliminate.Network := boxes.map (table v)

theorem same_scopes (boxes : List Tile) (v : Nat) :
    CoverEliminate.Scope.erase (network boxes v) = boxes.map Prod.fst := by
  simp only [CoverEliminate.Scope.erase,network,List.map_map,Function.comp_def,table]

private theorem network_zero (boxes : List Tile) (v : Nat) (picked : Names) :
    CoverEliminate.energy (network boxes v) picked ≤ 0 ↔
      ∀ t ∈ boxes,read picked (table v t) = 0 := by
  rw [Nat.le_zero]
  simp only [CoverEliminate.energy,network,List.map_map,Function.comp_def,List.sum_eq_zero_iff_forall_eq_nat]
  constructor
  · intro all t ht
    exact all _ (List.mem_map_of_mem ht)
  · intro all n hn
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hn
    exact all t ht

private theorem region_found {q : Query} {boxes : List Tile}
    (ready : GuardedRegions.collectAll ((regions q).map (region q)) = some boxes)
    (s : Names) (hs : s ∈ regions q) : ∃ t ∈ boxes,region q s = some t := by
  have yes := (GuardedRegions.collected ready).1 _ (List.mem_map_of_mem hs)
  cases h : region q s with
  | none => simp [h] at yes
  | some t => exact ⟨t,(GuardedRegions.collected ready).2 t |>.mpr (List.mem_map.mpr ⟨s,hs,h⟩),rfl⟩

theorem network_exact {q : Query} {boxes : List Tile}
    (width : ∀ r ∈ guard q,(clauseNames r).length ≤ 3)
    (ready : GuardedRegions.collectAll ((regions q).map (region q)) = some boxes) (v : Nat) :
    CoverEliminate.Within 0 (network (assembled q boxes) v) ↔
      ∃ a : Nat → Bool,q.1.eval a = true ∧ a v = true := by
  constructor
  · rintro ⟨picked,ok⟩
    have all := (network_zero _ _ _).mp ok
    have boundary : v ∈ q.2 → picked.contains v = true := by
      intro seen
      have read : read picked (table v (carrier v)) = 0 := all _ (by
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem seen)))
      exact List.contains_iff_mem.mpr ((carrier_read v picked v).mp read rfl)
    have guards : (guard q).eval picked.contains = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      ((clause_read (width r hr) picked v).mp (all _ (by
        exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr))))).1
    have localModels : ∀ s ∈ regions q,∃ a : Nat → Bool,
        Fits (localRows q.1 s) q.2 picked.contains a ∧ (v ∈ s → a v = true) := by
      intro s hs
      obtain ⟨t,ht,pickedT⟩ := region_found ready s hs
      exact ((region_read hs pickedT picked v).mp (all t (List.mem_append_right _ ht))).2
    have sem := observed_iff q picked.contains [v] (fun _ => true)
    obtain ⟨a,model,on⟩ := sem.mpr (by simpa only [List.mem_singleton,forall_eq] using (And.intro guards (And.intro boundary localModels)))
    exact ⟨a,model.1,on v List.mem_cons_self⟩
  · rintro ⟨a,model,on⟩
    let picked := (q.1.distinctVars ++ q.2).filter a
    have agrees {w : Nat} (hw : w ∈ q.2) : picked.contains w = a w := by
      simp [picked,hw]
    have mode : Fits q.1 q.2 picked.contains a := ⟨model,fun _ hw => (agrees hw).symm⟩
    have ⟨guards,_,localModels⟩ := (observed_iff q picked.contains [v] (fun _ => true)).mp
      ⟨a,mode,by simpa only [List.mem_singleton,forall_eq] using on⟩
    have boundary : v ∈ q.2 → v ∈ picked := fun hw => List.contains_iff_mem.mp ((agrees hw).trans on)
    refine ⟨picked,(network_zero _ _ _).mpr ?_⟩
    intro t ht
    rcases List.mem_append.mp ht with fields | inBox
    · rcases List.mem_append.mp fields with carrier_ | guard_
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp carrier_
        exact (carrier_read w picked v).mpr (fun e => boundary (e.symm ▸ hw))
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp guard_
        refine (clause_read (width r hr) picked v).mpr ⟨(CNF.eval_eq_true_iff ..).mp guards r hr,?_⟩
        intro appears
        obtain ⟨l,hl,eq⟩ := List.mem_map.mp (List.mem_dedup.mp appears)
        exact boundary (eq ▸ (mem_guard.mp hr).2 l hl)
    · obtain ⟨s,hs,selected⟩ := List.mem_map.mp ((GuardedRegions.collected ready).2 t |>.mp inBox)
      obtain ⟨b,fit,lit⟩ := localModels s hs
      exact (region_read hs selected picked v).mpr
        ⟨fun hv => boundary (List.contains_iff_mem.mp (List.mem_filter.mp hv).2),
          ⟨b,fit,fun hv => lit v List.mem_cons_self hv⟩⟩

#print axioms same_scopes
#print axioms network_exact

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables
