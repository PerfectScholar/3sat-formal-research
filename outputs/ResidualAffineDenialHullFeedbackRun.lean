import ResidualAffineDenialHullFeedback

namespace CanonicalResidual.AffineDenialHullFeedback

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PhaseJoin.AffineClauseVolume (Satisfiable)
open PinSummary.ExteriorScope
open AffinePreparedDenialTerminal (catalog catalog_eq covered demands demands_exact)
open AffineSharedElimination.Update (Book prepare)
open scoped List

set_option maxRecDepth 22500
set_option maxHeartbeats 4400000

private theorem consume_when_steady (f : CNF Nat) (p : Plan) (same : (pending p).length = p.length) :
    consume f p = (f,p.map Prod.fst) := by
  have all : ∀ item ∈ p,item.2.isNone = true := by
    intro item used
    by_contra no
    have shrinks : (p.filter fun item => item.2.isNone).length < p.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨item,used,no⟩
    simp only [pending,List.length_map] at same
    omega
  have remaining : pending p = p.map Prod.fst := by
    unfold pending
    rw [List.filter_eq_self.mpr all]
  have nothing : additions p = [] := by
    have empty : (p.map Prod.snd).flatMap (fun o : Option (CNF Nat) => o.getD []) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro row present
      obtain ⟨o,ho,hr⟩ := List.mem_flatMap.mp present
      obtain ⟨item,used,rfl⟩ := List.mem_map.mp ho
      have miss := Option.isNone_iff_eq_none.mp (all item used)
      simp [miss] at hr
    simp [additions,AffinePreparedDenialTerminal.packed,empty]
  simp [consume,nothing,remaining]

theorem advance_fixed_of_same (s : Agenda) (same : (advance s).2.length = s.2.length) :
    advance s = s := by
  have sz : (pending (planWith (roundFn s) s.2)).length = (planWith (roundFn s) s.2).length := by
    simpa only [advance,consume,planWith,roundFn,List.length_map] using same
  simpa [advance,planWith,roundFn,List.map_map,Function.comp_def] using
    consume_when_steady s.1 (planWith (roundFn s) s.2) sz

def tick (w : Work) : Work :=
  if w.1 then w
  else
    let next := advance w.2
    (next.2.length == w.2.2.length,next)

def begin (ds : Denials) : Work := (false,initial ds)

def trace (ds : Denials) : Work := tick^[ds.length+1] (begin ds)

def close (ds : Denials) : Agenda := (trace ds).2

theorem tick_width {w : Work} (thin : Thin w.2.1) : Thin (tick w).2.1 := by
  unfold tick
  split
  · exact thin
  · exact advance_width thin

theorem tick_budget (w : Work) : budget (tick w).2 ≤ budget w.2 := by
  unfold tick
  split
  · rfl
  · exact advance_budget _

theorem tick_pending (w : Work) : (tick w).2.2 <+ w.2.2 := by
  unfold tick
  split
  · exact List.Sublist.refl _
  · exact advance_pending _

theorem tick_scope {w : Work} (thin : Thin w.2.1) {v : Nat} (used : v ∈ (tick w).2.1.vars) :
    v ∈ w.2.1.vars ∨ v ∈ XORSAT.labels w.2.2.flatten := by
  unfold tick at used
  split at used
  · exact .inl used
  · exact advance_scope thin v used

theorem tick_exact {w : Work} (thin : Thin w.2.1) (a : Nat → Bool) :
    Models (tick w).2 a ↔ Models w.2 a := by
  unfold tick
  split
  · rfl
  · exact advance_exact thin a

private theorem count_while_moving (w : Work) (n : Nat) :
    (tick^[n] w).1 = false → n + (tick^[n] w).2.2.length ≤ w.2.2.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let curr := tick^[n] w
    intro still
    by_cases stopped : curr.1 = true
    · simp [tick,curr,stopped] at still
    · have before : curr.1 = false := Bool.eq_false_iff.mpr stopped
      have prior : n + curr.2.2.length ≤ w.2.2.length := ih before
      have le := (advance_pending curr.2).length_le
      have distinct : (advance curr.2).2.length ≠ curr.2.2.length := by
        intro same
        change (tick curr).1 = false at still
        simp [tick,before,same] at still
      have after : (tick curr).2.2.length = (advance curr.2).2.length := by simp [tick,before]
      change n + 1 + (tick curr).2.2.length ≤ w.2.2.length
      rw [after]
      omega

theorem trace_stops (ds : Denials) : (trace ds).1 = true := by
  by_contra! no
  have still : (trace ds).1 = false := Bool.eq_false_iff.mpr no
  have counts := count_while_moving (begin ds) (ds.length+1) still
  have bound := (initial_pending ds).length_le
  change ds.length+1 + (trace ds).2.2.length ≤ (initial ds).2.length at counts
  omega

private theorem when_stopped (ds : Denials) (n : Nat) :
    (tick^[n] (begin ds)).1 = true →
    advance (tick^[n] (begin ds)).2 = (tick^[n] (begin ds)).2 := by
  induction n with
  | zero => simp [begin]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let curr := tick^[n] (begin ds)
    change (tick curr).1 = true → advance (tick curr).2 = (tick curr).2
    intro done
    by_cases prior : curr.1 = true
    · have same : tick curr = curr := by simp [tick,prior]
      rw [same]
      exact ih prior
    · have mark : (advance curr.2).2.length = curr.2.2.length := by
        have flag : (tick curr).1 = ((advance curr.2).2.length == curr.2.2.length) := by
          simp [tick,prior]
        exact beq_iff_eq.mp (flag.symm.trans done)
      have shrunk : advance curr.2 = curr.2 := advance_fixed_of_same curr.2 mark
      have same : (tick curr).2 = curr.2 := by simp [tick,prior,shrunk]
      rw [same,shrunk]

theorem close_fixed (ds : Denials) : advance (close ds) = close ds :=
  when_stopped ds (ds.length+1) (trace_stops ds)

theorem close_width (ds : Denials) : Thin (close ds).1 := by
  have bounds (n : Nat) : Thin (tick^[n] (begin ds)).2.1 := by
    induction n with
    | zero => exact initial_width ds
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact tick_width ih
  exact bounds (ds.length+1)

theorem close_exact (ds : Denials) (a : Nat → Bool) :
    Models (close ds) a ↔ ∀ d ∈ ds, ¬ d.Holds a := by
  have each (n : Nat) : Thin (tick^[n] (begin ds)).2.1 ∧
      (Models (tick^[n] (begin ds)).2 a ↔ Models (initial ds) a) := by
    induction n with
    | zero => exact ⟨initial_width ds,Iff.rfl⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨tick_width ih.1,(tick_exact ih.1 a).trans ih.2⟩
  exact (each (ds.length+1)).2.trans (initial_exact ds a)

def inspect (s : Agenda) : Option Bool :=
  if (GuardImplicationTable.build s.1).1 then some false
  else if s.2.isEmpty then some true else none

theorem inspect_exact {s : Agenda} (width : Thin s.1) {b : Bool} (hit : inspect s = some b) :
    b = true ↔ ∃ a, Models s a := by
  unfold inspect at hit
  split at hit
  · rename_i dead
    obtain rfl := Option.some.inj hit
    exact iff_of_false Bool.false_ne_true (fun ⟨a,model,_⟩ =>
      (GuardImplicationTable.conflict_exact width).mp dead ⟨a,model⟩)
  · rename_i good
    split at hit
    · rename_i done
      have empty := List.isEmpty_iff.mp done
      obtain rfl := Option.some.inj hit
      have sat : s.1.Satisfiable := Classical.byContradiction
        (fun no => good ((GuardImplicationTable.conflict_exact width).mpr no))
      obtain ⟨a,model⟩ := sat
      exact iff_of_true rfl ⟨a,model,fun d used => (List.not_mem_nil (empty ▸ used)).elim⟩
    · cases hit

def decide (ds : Denials) : Option Bool := inspect (close ds)

theorem decide_exact {ds : Denials} {b : Bool} (hit : decide ds = some b) :
    b = true ↔ ∃ a : Nat → Bool,∀ d ∈ ds, ¬ d.Holds a :=
  (inspect_exact (close_width ds) hit).trans (exists_congr (close_exact ds))

private theorem tick_board (w : Work) : w.2.1 ⊆ (tick w).2.1 := by
  unfold tick
  split
  · exact fun _ h => h
  · exact fun _ h => List.mem_append_left _ h

private theorem close_board (ds : Denials) : (initial ds).1 ⊆ (close ds).1 := by
  have through (n : Nat) : (initial ds).1 ⊆ (tick^[n] (begin ds)).2.1 := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact fun _ h => tick_board _ (ih h)
  exact through (ds.length+1)

private theorem close_pending (ds : Denials) : (close ds).2 <+ (initial ds).2 := by
  have through (n : Nat) : (tick^[n] (begin ds)).2.2 <+ (initial ds).2 := by
    induction n with
    | zero => exact List.Sublist.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (tick_pending _).trans ih
  exact through (ds.length+1)

private theorem initial_inspect (ds : Denials) :
    inspect (initial ds) = AffinePreparedDenialTerminal.terminal (AffinePreparedDenialTerminal.pieces ds) := by
  have board : (initial ds).1 = AffinePreparedDenialTerminal.packed (AffinePreparedDenialTerminal.pieces ds) := by
    simp [initial,consume,additions,planWith,AffinePreparedDenialTerminal.pieces,List.map_map,Function.comp_def]
  have empty : (initial ds).2.isEmpty = AffinePreparedDenialTerminal.ready (AffinePreparedDenialTerminal.pieces ds) := by
    apply Bool.eq_iff_iff.mpr
    simp only [initial,consume,AffinePreparedDenialTerminal.ready,AffinePreparedDenialTerminal.pieces,List.all_eq_true]
    constructor
    · intro blank o seen
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp seen
      cases hit : SeedBinary.encode d with
      | none =>
        have blocked := pending_mem.mpr ⟨hd,hit⟩
        rw [List.isEmpty_iff.mp blank] at blocked
        exact (List.not_mem_nil blocked).elim
      | some out => rfl
    · intro good
      apply List.isEmpty_iff.mpr
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro d seen
      obtain ⟨hd,miss⟩ := pending_mem.mp seen
      have present := good _ (List.mem_map_of_mem hd)
      simp [miss] at present
  simp only [inspect,AffinePreparedDenialTerminal.terminal,board,empty]

theorem decide_retains {ds : Denials} {b : Bool}
    (prior : AffinePreparedDenialTerminal.terminal (AffinePreparedDenialTerminal.pieces ds) = some b) :
    decide ds = some b := by
  have first : inspect (initial ds) = some b := (initial_inspect ds).trans prior
  cases hit : decide ds with
  | some c =>
    have same := (decide_exact hit).trans
      ((exists_congr (initial_exact ds)).symm.trans (inspect_exact (initial_width ds) first).symm)
    rw [Bool.eq_iff_iff.mpr same]
  | none =>
    change inspect (close ds) = none at hit
    unfold inspect at first hit
    split at first
    · rename_i dead
      have targetDead : (GuardImplicationTable.build (close ds).1).1 = true :=
        (GuardImplicationTable.conflict_exact (close_width ds)).mpr
          (fun ⟨a,model⟩ => (GuardImplicationTable.conflict_exact (initial_width ds)).mp dead
            ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
              (CNF.eval_eq_true_iff ..).mp model r (close_board ds hr)⟩)
      simp [targetDead] at hit
    · split at first
      · rename_i empty
        have finalEmpty : (close ds).2.isEmpty = true := by
          have small := (close_pending ds).length_le
          rw [List.isEmpty_iff.mp empty] at small
          exact List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero small))
        split at hit
        · contradiction
        · simp at hit
      · contradiction

def solve (b : Book) (f : CNF Nat) : Option Bool :=
  let data := catalog b
  if covered data f then decide (demands data f) else none

theorem solve_exact {F : XORSAT.System} (live : XORSAT.Satisfiable F)
    {f : CNF Nat} {b : Bool} (hit : solve (prepare F) f = some b) :
    b = true ↔ Satisfiable (F,f) := by
  unfold solve at hit
  rw [catalog_eq] at hit
  dsimp only at hit
  split at hit
  · rename_i covers
    refine (decide_exact hit).trans ?_
    constructor
    · rintro ⟨seed,accepted⟩
      have tapeLive : (SignedAffineStamps.certificate F).2 = true :=
        (SignedAffineStamps.analyze_live F).mpr live
      obtain ⟨model,valid,reads⟩ := SignedAffineStamps.seed_model F tapeLive
        (seed := (XORSAT.labels F).map seed) (List.length_map _)
      exact ⟨model,valid,(demands_exact reads covers).mp accepted⟩
    · rintro ⟨a,affine,ordinary⟩
      have reads : SeedBinary.Reads F a a := fun _ hv => SignedAffineStamps.stamp_value F affine hv
      exact ⟨a,(demands_exact reads covers).mpr ordinary⟩
  · cases hit

theorem solve_retains {book : Book} {f : CNF Nat} {b : Bool}
    (prior : AffinePreparedDenialTerminal.solve book f = some b) : solve book f = some b := by
  unfold AffinePreparedDenialTerminal.solve at prior
  unfold solve
  dsimp only at prior ⊢
  split at prior
  · rename_i good
    rw [ite_eq_left good]
    exact decide_retains prior
  · contradiction

#print axioms decide_retains
#print axioms solve_retains
#print axioms advance_fixed_of_same
#print axioms tick_width
#print axioms tick_budget
#print axioms tick_pending
#print axioms tick_scope
#print axioms tick_exact
#print axioms trace_stops
#print axioms close_fixed
#print axioms close_exact
#print axioms inspect_exact
#print axioms decide_exact
#print axioms solve_exact

end CanonicalResidual.AffineDenialHullFeedback
