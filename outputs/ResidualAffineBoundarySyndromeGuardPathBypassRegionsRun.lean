import ResidualAffineBoundarySyndromeGuardPathBypassRegions

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open Propagation (Feasible enabled HasModel)
open Factors (Between)
open BypassPairs (clausePair clausePair_exact retained retained_spec)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (holds_agree)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire Arc ReachEnd Respects on active active_mem reach_mono reach_iff_no_model Agree valid decoded decode_exact)

set_option maxHeartbeats 1300000
set_option maxRecDepth 4200

def fromEntry (o : Oracle) (outgoing : List Wire) (w : Wire) : CNF Nat :=
  (outgoing.filter fun z => reads o w.2.2 z.2.1).map (clausePair w)

def pairTable (o : Oracle) (ins outs : List Wire) : CNF Nat :=
  (ins.flatMap (fromEntry o outs)).dedup

def charges (ws : List Wire) (ps : List Nat) : CNF Nat :=
  pairTable (table (core ws ps)) (entering ws ps) (leaving ws ps)

def strip (ws : List Wire) : CNF Nat × List Wire :=
  let ps := ports ws
  (charges ws ps,retained ws ps)

theorem charges_exact (ws : List Wire) (ps : List Nat) (a : Assignment) :
    (charges ws ps).eval a = true ↔
      ∀ w ∈ entering ws ps, ∀ z ∈ leaving ws ps, Between (core ws ps) w.2.2 z.2.1 →
        ¬ (on (enabled a) w.1 = true ∧ on (enabled a) z.1 = true) := by
  simp only [CNF.eval_eq_true_iff,charges,pairTable,List.mem_dedup,List.forall_mem_flatMap,
    fromEntry,List.forall_mem_map,clausePair_exact]
  constructor
  · intro h w hw z hz path
    exact h w hw z (List.mem_filter.mpr ⟨hz,(reads_exact ..).mpr path⟩)
  · intro h w hw z hz
    obtain ⟨listed,reads⟩ := List.mem_filter.mp hz
    exact h w hw z listed ((reads_exact ..).mp reads)

theorem charges_width (ws : List Wire) (ps : List Nat) : ∀ g ∈ charges ws ps, g.length ≤ 2 := by
  simp only [charges,pairTable,List.mem_dedup,List.forall_mem_flatMap,fromEntry,List.forall_mem_map]
  rintro ⟨_ | _,_⟩ _ ⟨_ | _,_⟩ _ <;> simp [clausePair]

theorem strip_width (ws : List Wire) : ∀ g ∈ (strip ws).1, g.length ≤ 2 :=
  charges_width ws (ports ws)

private theorem core_active {ws : List Wire} (a : Assignment) :
    core ws (ports ws) ⊆ active ws (enabled a) := by
  intro e he
  obtain ⟨w,hw,left,right,rfl⟩ := core_spec.mp he
  have joined : internal w = true := Bool.and_eq_true_iff.mpr ⟨port_interior left,port_interior right⟩
  have none := port_edge_unguarded hw left joined
  exact active_mem.mpr ⟨w,hw,by simp [on,none],rfl⟩

private theorem no_paired_passage {ws : List Wire} {a : Assignment} (safe : Feasible ws a) :
    (charges ws (ports ws)).eval a = true := by
  apply (charges_exact ..).mpr
  rintro w hw z hz conn ⟨first,last⟩
  obtain ⟨inWs,fromStart,_⟩ := entering_spec.mp hw
  obtain ⟨outWs,_,toEnd⟩ := leaving_spec.mp hz
  have inside : Between (active ws (enabled a)) w.2.2 z.2.1 :=
    Relation.ReflTransGen.mono (fun _ _ e => core_active a e) _ _ conn
  have source : Arc (active ws (enabled a)) 0 w.2.2 :=
    active_mem.mpr ⟨w,inWs,first,Prod.ext fromStart rfl⟩
  have sink : Arc (active ws (enabled a)) z.2.1 1 :=
    active_mem.mpr ⟨z,outWs,last,Prod.ext rfl toEnd⟩
  exact safe (((Relation.ReflTransGen.single source).trans inside).tail sink)

theorem strip_exact (ws : List Wire) (a : Assignment) :
    Feasible ws a ↔ (strip ws).1.eval a = true ∧ Feasible (strip ws).2 a := by
  change Feasible ws a ↔ (charges ws (ports ws)).eval a = true ∧ Feasible (retained ws (ports ws)) a
  constructor
  · intro safe
    refine ⟨no_paired_passage safe,fun conn => safe (reach_mono (fun _ h => ?_) conn)⟩
    obtain ⟨w,seen,on,rfl⟩ := active_mem.mp h
    exact active_mem.mpr ⟨w,(retained_spec.mp seen).1,on,rfl⟩
  · rintro ⟨paid,safe⟩ route
    classical
    let ps := ports ws
    have existsCut : ∃ y : Assignment, y 0 = true ∧ y 1 = false ∧
        Respects (active (retained ws ps) (enabled a)) y := by
      by_contra no
      exact safe ((reach_iff_no_model _).mpr no)
    obtain ⟨y,start,stop,rules⟩ := existsCut
    let visit (v : Nat) := ∃ w ∈ entering ws ps, on (enabled a) w.1 = true ∧ Between (core ws ps) w.2.2 v
    let lifted (v : Nat) := if v ∈ ps then decide (visit v) else y v
    have enterModel {v : Nat} (h : v ∈ ps) : lifted v = true ↔ visit v := by simp [lifted,h]
    have outside {v : Nat} (h : v ∉ ps) : lifted v = y v := by simp [lifted,h]
    have notStart : 0 ∉ ps := fun h => (inner_exact _ |>.mp (port_interior h)).1 rfl
    have notStop : 1 ∉ ps := fun h => (inner_exact _ |>.mp (port_interior h)).2 rfl
    have liftedStart := (outside notStart).trans start
    have liftedStop := (outside notStop).trans stop
    apply (reach_iff_no_model _).mp route
    refine ⟨lifted,liftedStart,liftedStop,?_⟩
    intro e he source
    obtain ⟨w,hw,opens,rfl⟩ := active_mem.mp he
    by_cases src : w.2.1 ∈ ps
    · obtain ⟨entry,hEntry,openEntry,path⟩ := (enterModel src).mp source
      by_cases dst : w.2.2 ∈ ps
      · have arc : Arc (core ws ps) w.2.1 w.2.2 := core_spec.mpr ⟨w,hw,src,dst,rfl⟩
        exact (enterModel dst).mpr ⟨entry,hEntry,openEntry,path.tail arc⟩
      · by_cases atStart : w.2.2 = 0
        · simpa only [atStart] using liftedStart
        have atEnd : w.2.2 = 1 := by
          by_contra notEnd
          have both : internal w = true := Bool.and_eq_true_iff.mpr
            ⟨port_interior src,(inner_exact _).mpr ⟨atStart,notEnd⟩⟩
          exact dst ((linked_ports hw both).mp src)
        exact ((charges_exact ..).mp paid entry hEntry w (leaving_spec.mpr ⟨hw,src,atEnd⟩)
          path ⟨openEntry,opens⟩).elim
    · by_cases dst : w.2.2 ∈ ps
      · by_cases atEnd : w.2.1 = 1
        · rw [atEnd,liftedStop] at source
          contradiction
        have atStart : w.2.1 = 0 := by
          by_contra notStart
          have both : internal w = true := Bool.and_eq_true_iff.mpr
            ⟨(inner_exact _).mpr ⟨notStart,atEnd⟩,port_interior dst⟩
          exact src ((linked_ports hw both).mpr dst)
        exact (enterModel dst).mpr ⟨w,entering_spec.mpr ⟨hw,atStart,dst⟩,opens,.refl⟩
      · have edge : w.2 ∈ active (retained ws ps) (enabled a) :=
          active_mem.mpr ⟨w,retained_spec.mpr ⟨hw,src,dst⟩,opens,rfl⟩
        rw [outside dst]
        exact rules _ edge ((outside src).symm.trans source)

def solveGraph (cap : Nat) (F : Equations) (ws : List Wire) : Option Bool :=
  let result := strip ws
  BypassPairs.solveReduced cap F result.1 result.2

theorem solveGraph_exact {cap : Nat} {F : Equations} {ws : List Wire} {b : Bool}
    (found : solveGraph cap F ws = some b) : b = true ↔ HasModel F ws := by
  rw [BypassPairs.solveReduced_exact (strip_width ws) found]
  exact exists_congr fun a => and_congr_right (fun _ => (strip_exact ws a).symm)

theorem solveGraph_total {cap : Nat} {F G : Equations} {ws : List Wire}
    (frame : AffineWidthTwo.replace F = some G) (kept : (Factors.factor cap (strip ws).2).isSome = true) :
    (solveGraph cap F ws).isSome = true := by
  simp only [solveGraph,BypassPairs.solveReduced,frame,Option.bind_some]
  exact BypassPairs.solveOracle_total kept

def solveAt (cap : Nat) (q : State) (extra : List Nat) : Option Bool :=
  let ns := visible q.1 extra
  if valid ns q.2 then solveGraph cap q.1 (decoded ns q.2) else none

theorem solveAt_exact {cap : Nat} {q : State} {extra : List Nat} {b : Bool}
    (found : solveAt cap q extra = some b) : b = true ↔ Satisfiable q := by
  simp only [solveAt] at found
  split at found
  · rename_i approved
    rw [solveGraph_exact found]
    constructor
    · rintro ⟨a,frame,body⟩
      obtain ⟨v,agree,sat⟩ := (decode_exact approved a).mp body
      have preserved : q.1.Holds a ↔ q.1.Holds v := by
        apply holds_agree (ns := visible q.1 extra)
        · intro e he l hl
          exact List.mem_append_right _ (XORSAT.mem_labels.mpr ⟨e,he,hl⟩)
        · exact agree
      exact ⟨v,preserved.mp frame,sat⟩
    · rintro ⟨a,frame,sat⟩
      exact ⟨a,frame,(decode_exact approved a).mpr ⟨a,fun _ _ => rfl,sat⟩⟩
  · contradiction

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions
