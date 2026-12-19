import ResidualAffineBoundarySyndromeGuardPathPropagationNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs

open Cslib.Logic.PL
open Cofactor (Assignment)
open Propagation (Feasible enabled)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach
  (Wire Edge ReachEnd Respects active active_mem active_mono on reach_mono reach_iff_no_model)

set_option maxHeartbeats 850000
set_option maxRecDepth 3700

def touches (v : Nat) (e : Edge) : Bool := e.1 == v || e.2 == v

def contributes (v : Nat) (e : Edge) : Bool := e == (0,v) || e == (v,1)

def removable (ws : List Wire) (v : Nat) : Bool :=
  v != 0 && v != 1 && ws.all (fun w => !touches v w.2 || contributes v w.2)

def pivots (ws : List Wire) : List Nat := (Factors.vertices ws).filter (removable ws)

def retained (ws : List Wire) (ports : List Nat) : List Wire :=
  ws.filter fun w => !ports.contains w.2.1 && !ports.contains w.2.2

def entrances (ws : List Wire) (p : Nat) : List Wire := ws.filter fun w => w.2 == (0,p)

def exits (ws : List Wire) (p : Nat) : List Wire := ws.filter fun w => w.2 == (p,1)

def clausePair (w z : Wire) : Clause Nat := w.1.toList ++ z.1.toList

def connect (left right : List Wire) : CNF Nat :=
  left.flatMap fun w => right.map (clausePair w)

def charges (ws : List Wire) (ports : List Nat) : CNF Nat :=
  (ports.flatMap fun p => connect (entrances ws p) (exits ws p)).dedup

def strip (ws : List Wire) : CNF Nat × List Wire :=
  let ps := pivots ws
  (charges ws ps,retained ws ps)

theorem removable_exact {ws : List Wire} {p : Nat} :
    removable ws p = true ↔ p ≠ 0 ∧ p ≠ 1 ∧
      ∀ w ∈ ws, (w.2.1 = p ∨ w.2.2 = p) → (w.2 = (0,p) ∨ w.2 = (p,1)) := by
  simp only [removable,touches,contributes,Bool.and_eq_true,Bool.or_eq_true,
    List.all_eq_true,bne_iff_ne,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨start,stop⟩,all⟩
    refine ⟨start,stop,fun w hw endpoint => (all w hw).elim (fun h => ?_) id⟩
    exact (h (by simpa only [Bool.or_eq_true,beq_iff_eq] using endpoint)).elim
  · rintro ⟨start,stop,all⟩
    refine ⟨⟨start,stop⟩,fun w hw => ?_⟩
    by_cases affected : w.2.1 = p ∨ w.2.2 = p
    · exact Or.inr (all w hw affected)
    · exact Or.inl (fun hit => affected (by simpa only [Bool.or_eq_true,beq_iff_eq] using hit))

theorem pivots_spec {ws : List Wire} {p : Nat} (hit : p ∈ pivots ws) :
    p ≠ 0 ∧ p ≠ 1 ∧
      ∀ w ∈ ws, (w.2.1 = p ∨ w.2.2 = p) → (w.2 = (0,p) ∨ w.2 = (p,1)) :=
  removable_exact.mp (List.mem_filter.mp hit).2

theorem retained_spec {ws : List Wire} {ps : List Nat} {w : Wire} :
    w ∈ retained ws ps ↔ w ∈ ws ∧ w.2.1 ∉ ps ∧ w.2.2 ∉ ps := by
  simp [retained,List.mem_filter]

theorem entrances_spec {ws : List Wire} {p : Nat} {w : Wire} :
    w ∈ entrances ws p ↔ w ∈ ws ∧ w.2 = (0,p) := by
  simp [entrances,List.mem_filter]

theorem exits_spec {ws : List Wire} {p : Nat} {w : Wire} :
    w ∈ exits ws p ↔ w ∈ ws ∧ w.2 = (p,1) := by
  simp [exits,List.mem_filter]

theorem clausePair_exact (a : Assignment) (w z : Wire) :
    (clausePair w z).eval a = true ↔ ¬ (on (enabled a) w.1 = true ∧ on (enabled a) z.1 = true) := by
  rcases w with ⟨_ | l,e⟩ <;> rcases z with ⟨_ | r,d⟩
  · simp [clausePair,on]
  · simp [clausePair,on,enabled,Clause.eval_cons,Clause.eval_nil]
  · simp [clausePair,on,enabled,Clause.eval_cons,Clause.eval_nil]
  · simp only [clausePair,Option.toList_some,List.singleton_append,Clause.eval_cons,Clause.eval_nil,
      on,Option.elim_some,enabled]
    cases l.eval a <;> cases r.eval a <;> decide

theorem charges_exact (ws : List Wire) (ps : List Nat) (a : Assignment) :
    (charges ws ps).eval a = true ↔
      ∀ p ∈ ps, ∀ w ∈ entrances ws p, ∀ z ∈ exits ws p,
        ¬ (on (enabled a) w.1 = true ∧ on (enabled a) z.1 = true) := by
  simp only [CNF.eval_eq_true_iff,charges,List.mem_dedup,connect,List.forall_mem_flatMap,
    List.forall_mem_map,clausePair_exact]

theorem charges_width (ws : List Wire) (ps : List Nat) :
    ∀ row ∈ charges ws ps, row.length ≤ 2 := by
  simp only [charges,List.mem_dedup,connect,List.forall_mem_flatMap,List.forall_mem_map,clausePair]
  rintro _ _ ⟨_ | _,_⟩ _ ⟨_ | _,_⟩ _ <;> simp

theorem strip_width (ws : List Wire) : ∀ r ∈ (strip ws).1, r.length ≤ 2 :=
  charges_width ws (pivots ws)

private theorem old_avoids_pair {ws : List Wire} {a : Assignment} (safe : Feasible ws a) :
    (charges ws (pivots ws)).eval a = true := by
  apply (charges_exact ..).mpr
  rintro p _ w hin z hout ⟨src,dst⟩
  have stepIn : (0,p) ∈ active ws (enabled a) :=
    active_mem.mpr ⟨w,(entrances_spec.mp hin).1,src,(entrances_spec.mp hin).2⟩
  have stepOut : (p,1) ∈ active ws (enabled a) :=
    active_mem.mpr ⟨z,(exits_spec.mp hout).1,dst,(exits_spec.mp hout).2⟩
  exact safe ((Relation.ReflTransGen.single stepIn).tail stepOut)

theorem strip_exact (ws : List Wire) (a : Assignment) :
    Feasible ws a ↔ (strip ws).1.eval a = true ∧ Feasible (strip ws).2 a := by
  change Feasible ws a ↔ (charges ws (pivots ws)).eval a = true ∧ Feasible (retained ws (pivots ws)) a
  constructor
  · intro safe
    refine ⟨old_avoids_pair safe,fun route => safe (reach_mono (fun _ h => ?_) route)⟩
    obtain ⟨w,seen,on,rfl⟩ := active_mem.mp h
    exact active_mem.mpr ⟨w,(retained_spec.mp seen).1,on,rfl⟩
  · rintro ⟨paid,safe⟩ bad
    let ps := pivots ws
    let isOpen (w : Wire) := on (enabled a) w.1
    have existsCut : ∃ y : Assignment, y 0 = true ∧ y 1 = false ∧
        Respects (active (retained ws ps) (enabled a)) y := by
      by_contra no
      exact safe ((reach_iff_no_model _).mpr no)
    obtain ⟨y,start,stop,rules⟩ := existsCut
    have notStart : 0 ∉ ps := fun h => (pivots_spec h).1 rfl
    have notStop : 1 ∉ ps := fun h => (pivots_spec h).2.1 rfl
    let lifted (v : Nat) := if v ∈ ps then (entrances ws v).any isOpen else y v
    have liftedStart : lifted 0 = true := by simp [lifted,notStart,start]
    have liftedStop : lifted 1 = false := by simp [lifted,notStop,stop]
    apply (reach_iff_no_model _).mp bad
    refine ⟨lifted,liftedStart,liftedStop,?_⟩
    intro e he source
    obtain ⟨w,hw,opens,rfl⟩ := active_mem.mp he
    by_cases sourceRemoved : w.2.1 ∈ ps
    · let p := w.2.1
      have classified := (pivots_spec sourceRemoved).2.2 w hw (Or.inl rfl)
      have outgoing : w.2 = (p,1) := classified.resolve_left
        (fun impossible => (pivots_spec sourceRemoved).1 (congrArg Prod.fst impossible))
      have inOpen : (entrances ws p).any isOpen = true := by simpa [lifted,sourceRemoved,p] using source
      obtain ⟨incoming,hm,hit⟩ := List.any_eq_true.mp inOpen
      exact ((charges_exact ..).mp paid p sourceRemoved incoming hm w (exits_spec.mpr ⟨hw,outgoing⟩)
        ⟨hit,opens⟩).elim
    · by_cases targetRemoved : w.2.2 ∈ ps
      · let p := w.2.2
        have classified := (pivots_spec targetRemoved).2.2 w hw (Or.inr rfl)
        have incoming : w.2 = (0,p) := classified.resolve_right
          (fun impossible => (pivots_spec targetRemoved).2.1 (congrArg Prod.snd impossible))
        have hit : (entrances ws p).any isOpen = true :=
          List.any_eq_true.mpr ⟨w,entrances_spec.mpr ⟨hw,incoming⟩,opens⟩
        simpa [lifted,targetRemoved,p] using hit
      · have edge : w.2 ∈ active (retained ws ps) (enabled a) :=
          active_mem.mpr ⟨w,retained_spec.mpr ⟨hw,sourceRemoved,targetRemoved⟩,opens,rfl⟩
        have fromY : y w.2.1 = true := by simpa [lifted,sourceRemoved] using source
        simpa [lifted,targetRemoved] using rules _ edge fromY

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs
