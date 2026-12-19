import ResidualAffineBoundarySyndromeGuardPathOneMiddle

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle

open Cslib.Logic.PL
open Cofactor (Assignment)
open Propagation (Feasible enabled)
open Factors (Between)
open BypassRegions (entering leaving entering_spec leaving_spec table reads reads_exact inner_exact)
open BypassPairs (retained retained_spec clausePair clausePair_exact)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire Arc ReachEnd Respects active active_mem on reach_mono reach_iff_no_model)

set_option maxHeartbeats 1550000
set_option maxRecDepth 4400

def clauseTriple (w m z : Wire) : Clause Nat :=
  w.1.toList ++ m.1.toList ++ z.1.toList

def afterMiddle (o : Oracle) (outs : List Wire) (w m : Wire) : CNF Nat :=
  (outs.filter (fun z => reads o m.2.2 z.2.1)).map (clauseTriple w m)

def withMiddle (o : Oracle) (mids outs : List Wire) (w : Wire) : CNF Nat :=
  (mids.filter (fun m => reads o w.2.2 m.2.1)).flatMap (afterMiddle o outs w)

def chargeTable (o : Oracle) (ins mids outs : List Wire) : CNF Nat :=
  (BypassRegions.pairTable o ins outs ++ ins.flatMap (withMiddle o mids outs)).dedup

def charges (ws : List Wire) (ps : List Nat) : CNF Nat :=
  chargeTable (table (bareCore ws ps)) (entering ws ps) (taggedCore ws ps) (leaving ws ps)

def strip (ws : List Wire) : CNF Nat × List Wire :=
  let ps := ports ws
  (charges ws ps,retained ws ps)

private theorem tagExact (a : Assignment) (w : Wire) :
    (∃ l ∈ w.1.toList, a l.1 = l.2) ↔ ¬ on (enabled a) w.1 = true := by
  cases w.1 <;> simp [on,enabled]

theorem tripleExact (a : Assignment) (w m z : Wire) :
    (clauseTriple w m z).eval a = true ↔
      ¬ (on (enabled a) w.1 = true ∧ on (enabled a) m.1 = true ∧ on (enabled a) z.1 = true) := by
  simp only [Clause.eval_eq_true_iff,clauseTriple,List.mem_append,or_and_right,exists_or,tagExact]
  tauto

def NoBarePair (ws : List Wire) (ps : List Nat) (a : Assignment) : Prop :=
  ∀ w ∈ entering ws ps, ∀ z ∈ leaving ws ps, Between (bareCore ws ps) w.2.2 z.2.1 →
    ¬ (on (enabled a) w.1 = true ∧ on (enabled a) z.1 = true)

def NoTriple (ws : List Wire) (ps : List Nat) (a : Assignment) : Prop :=
  ∀ w ∈ entering ws ps, ∀ m ∈ taggedCore ws ps, ∀ z ∈ leaving ws ps,
    Between (bareCore ws ps) w.2.2 m.2.1 → Between (bareCore ws ps) m.2.2 z.2.1 →
      ¬ (on (enabled a) w.1 = true ∧ on (enabled a) m.1 = true ∧ on (enabled a) z.1 = true)

theorem charges_exact (ws : List Wire) (ps : List Nat) (a : Assignment) :
    (charges ws ps).eval a = true ↔ NoBarePair ws ps a ∧ NoTriple ws ps a := by
  simp only [charges,chargeTable,CNF.eval_eq_true_iff,List.mem_dedup,List.forall_mem_append,NoBarePair,NoTriple,
    BypassRegions.pairTable,BypassRegions.fromEntry,List.forall_mem_flatMap,withMiddle,afterMiddle,
    List.forall_mem_map,List.forall_mem_filter,reads_exact,clausePair_exact,tripleExact]
  constructor
  · exact fun ⟨pairs,triples⟩ => ⟨pairs,fun w hw m hm z hz front back => triples w hw m hm front z hz back⟩
  · exact fun ⟨pairs,triples⟩ => ⟨pairs,fun w hw m hm front z hz back => triples w hw m hm z hz front back⟩

theorem charges_width (ws : List Wire) (ps : List Nat) : ∀ q ∈ charges ws ps, q.length ≤ 3 := by
  simp only [charges,chargeTable,List.mem_dedup,List.forall_mem_append,BypassRegions.pairTable,
    BypassRegions.fromEntry,List.forall_mem_flatMap,withMiddle,afterMiddle,List.forall_mem_map]
  constructor
  · rintro ⟨_ | _,_⟩ _ ⟨_ | _,_⟩ _ <;> simp [clausePair]
  · rintro ⟨_ | _,_⟩ _ ⟨_ | _,_⟩ _ ⟨_ | _,_⟩ _ <;> simp [clauseTriple]

private theorem bare_active {ws : List Wire} {ps : List Nat} (a : Assignment) :
    bareCore ws ps ⊆ active ws (enabled a) := by
  intro e he
  obtain ⟨w,hw,_,_,bare,rfl⟩ := bareCore_spec.mp he
  exact active_mem.mpr ⟨w,hw,by simp [on,bare],rfl⟩

private theorem through_bare {ws : List Wire} {ps : List Nat} {u v : Nat} (a : Assignment)
    (path : Between (bareCore ws ps) u v) : Between (active ws (enabled a)) u v :=
  Relation.ReflTransGen.mono (fun _ _ h => bare_active a h) _ _ path

private theorem entrance_arc {ws : List Wire} {ps : List Nat} {w : Wire} {a : Assignment}
    (entered : w ∈ entering ws ps) (passes : on (enabled a) w.1 = true) :
    Arc (active ws (enabled a)) 0 w.2.2 := by
  obtain ⟨seen,anchor,_⟩ := entering_spec.mp entered
  exact active_mem.mpr ⟨w,seen,passes,Prod.ext anchor rfl⟩

private theorem exit_arc {ws : List Wire} {ps : List Nat} {w : Wire} {a : Assignment}
    (exited : w ∈ leaving ws ps) (passes : on (enabled a) w.1 = true) :
    Arc (active ws (enabled a)) w.2.1 1 := by
  obtain ⟨seen,_,anchor⟩ := leaving_spec.mp exited
  exact active_mem.mpr ⟨w,seen,passes,Prod.ext rfl anchor⟩

private theorem necessary {ws : List Wire} {ps : List Nat} {a : Assignment} (safe : Feasible ws a) :
    (charges ws ps).eval a = true := by
  apply (charges_exact ..).mpr
  constructor
  · rintro w hw z hz path ⟨first,last⟩
    exact safe (((Relation.ReflTransGen.single (entrance_arc hw first)).trans (through_bare a path)).tail
      (exit_arc hz last))
  · rintro w hw m hm z hz front back ⟨first,mid,last⟩
    have bridge : Arc (active ws (enabled a)) m.2.1 m.2.2 :=
      active_mem.mpr ⟨m,(taggedCore_spec.mp hm).1,mid,rfl⟩
    have start := (Relation.ReflTransGen.single (entrance_arc hw first)).trans (through_bare a front)
    exact safe ((((start.tail bridge).trans (through_bare a back))).tail (exit_arc hz last))

theorem strip_exact (ws : List Wire) (a : Assignment) :
    Feasible ws a ↔ (strip ws).1.eval a = true ∧ Feasible (strip ws).2 a := by
  change Feasible ws a ↔ (charges ws (ports ws)).eval a = true ∧ Feasible (retained ws (ports ws)) a
  constructor
  · intro safe
    refine ⟨necessary safe,fun path => safe (reach_mono (fun _ h => ?_) path)⟩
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
    let bare (v : Nat) := ∃ w ∈ entering ws ps, on (enabled a) w.1 = true ∧ Between (bareCore ws ps) w.2.2 v
    let once (v : Nat) := ∃ w ∈ entering ws ps, ∃ m ∈ taggedCore ws ps,
      on (enabled a) w.1 = true ∧ on (enabled a) m.1 = true ∧
        Between (bareCore ws ps) w.2.2 m.2.1 ∧ Between (bareCore ws ps) m.2.2 v
    let lifted (v : Nat) := if v ∈ ps then decide (bare v ∨ once v) else y v
    have enterModel {v : Nat} (h : v ∈ ps) : lifted v = true ↔ bare v ∨ once v := by simp [lifted,h]
    have outside {v : Nat} (h : v ∉ ps) : lifted v = y v := by simp [lifted,h]
    have liftedStart := (outside (fun h => (inner_exact _ |>.mp (port_inner h)).1 rfl)).trans start
    have liftedStop := (outside (fun h => (inner_exact _ |>.mp (port_inner h)).2 rfl)).trans stop
    apply (reach_iff_no_model _).mp route
    refine ⟨lifted,liftedStart,liftedStop,?_⟩
    intro e he source
    obtain ⟨w,hw,opens,rfl⟩ := active_mem.mp he
    by_cases src : w.2.1 ∈ ps
    · have seenFrom := (enterModel src).mp source
      by_cases dst : w.2.2 ∈ ps
      · apply (enterModel dst).mpr
        cases guard : w.1 with
        | none =>
          have edge : Arc (bareCore ws ps) w.2.1 w.2.2 := bareCore_spec.mpr ⟨w,hw,src,dst,guard,rfl⟩
          rcases seenFrom with ⟨q,hq,yes,walk⟩ | ⟨q,hq,m,hm,yes,mid,front,back⟩
          · exact Or.inl ⟨q,hq,yes,walk.tail edge⟩
          · exact Or.inr ⟨q,hq,m,hm,yes,mid,front,back.tail edge⟩
        | some l =>
          have tagged : w ∈ taggedCore ws ps := taggedCore_spec.mpr ⟨hw,src,dst,by simp [guard]⟩
          rcases seenFrom with ⟨q,hq,yes,walk⟩ | ⟨q,hq,m,hm,yes,mid,front,back⟩
          · exact Or.inr ⟨q,hq,w,tagged,yes,opens,walk,.refl⟩
          · exact (no_second_middle hm tagged back).elim
      · by_cases atStart : w.2.2 = 0
        · simpa only [atStart] using liftedStart
        have atEnd : w.2.2 = 1 := by
          by_contra notEnd
          have both : BypassRegions.internal w = true := Bool.and_eq_true_iff.mpr
            ⟨port_inner src,(inner_exact _).mpr ⟨atStart,notEnd⟩⟩
          exact dst ((linked_ports hw both).mp src)
        have out : w ∈ leaving ws ps := leaving_spec.mpr ⟨hw,src,atEnd⟩
        have forbidden := (charges_exact ..).mp paid
        rcases seenFrom with ⟨q,hq,yes,walk⟩ | ⟨q,hq,m,hm,yes,mid,front,back⟩
        · exact (forbidden.1 q hq w out walk ⟨yes,opens⟩).elim
        · exact (forbidden.2 q hq m hm w out front back ⟨yes,mid,opens⟩).elim
    · by_cases dst : w.2.2 ∈ ps
      · by_cases atEnd : w.2.1 = 1
        · rw [atEnd,liftedStop] at source
          contradiction
        have atStart : w.2.1 = 0 := by
          by_contra notStart
          have both : BypassRegions.internal w = true := Bool.and_eq_true_iff.mpr
            ⟨(inner_exact _).mpr ⟨notStart,atEnd⟩,port_inner dst⟩
          exact src ((linked_ports hw both).mpr dst)
        exact (enterModel dst).mpr (Or.inl ⟨w,entering_spec.mpr ⟨hw,atStart,dst⟩,opens,.refl⟩)
      · have edge : w.2 ∈ active (retained ws ps) (enabled a) :=
          active_mem.mpr ⟨w,retained_spec.mpr ⟨hw,src,dst⟩,opens,rfl⟩
        rw [outside dst]
        exact rules _ edge ((outside src).symm.trans source)

end CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle
