import ResidualCyclicWindowAffineLeafContraction

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LeafContraction

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn Board)
open TwoTerminal (Names mem_local)
open OneBitBranch (one blockQuery LeafFeasible restrictions)

set_option maxHeartbeats 2050000
set_option maxRecDepth 16000

abbrev Packet := Names × Rows
abbrev Stage := State × Bool

def offer (cap : Nat) (s : State) (g : Names) : Option Packet :=
  if (TwoTerminal.localRows s.2 g).isEmpty then none
  else (one s.1 g).bind fun e =>
    (Component.solvePieces cap (blockQuery s g [OneBitBranch.pin g e false])).bind fun l =>
      (Component.solvePieces cap (blockQuery s g [OneBitBranch.pin g e true])).map fun r =>
        (g,restrictions g e l r)

def pick (cap : Nat) (s : State) : Option Packet :=
  (Marginal.layout s).findSome? (offer cap s)

def tick (cap : Nat) (ns : Names) (stage : Stage) : Stage :=
  if stage.2 then stage
  else (pick cap stage.1).elim (stage.1,true) (fun p => (contract ns stage.1 p.1 p.2,false))

def initial (s : State) : Stage :=
  ((AffineRows.normalize (XORSAT.labels s.1) s.1,s.2),false)

def close (cap : Nat) (s : State) : Stage :=
  s.2.foldl (fun stage _ => tick cap (XORSAT.labels s.1) stage) (initial s)

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  let reduced := (close cap s).1
  if reduced.2.isEmpty then some (XORSAT.solve reduced.1)
  else OneBitBranch.solveResidual cap reduced

theorem offer_exact {cap : Nat} {s : State} {g : Names} {p : Packet}
    (got : offer cap s g = some p) :
    TwoTerminal.localRows s.2 g ≠ [] ∧ ∃ e l r, one s.1 g = some e ∧
      Component.solvePieces cap (blockQuery s g [OneBitBranch.pin g e false]) = some l ∧
      Component.solvePieces cap (blockQuery s g [OneBitBranch.pin g e true]) = some r ∧
      p = (g,restrictions g e l r) := by
  by_cases empty : (TwoTerminal.localRows s.2 g).isEmpty = true
  · simp [offer,empty] at got
  · have tail := show (one s.1 g).bind _ = some p by
      simpa only [offer,ite_eq_right empty] using got
    obtain ⟨e,axis,rest⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨l,left,last⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨r,right,shape⟩ := Option.map_eq_some_iff.mp last
    exact ⟨fun nil => empty (List.isEmpty_iff.mpr nil),e,l,r,axis,left,right,shape.symm⟩

theorem pick_exact {cap : Nat} {s : State} {p : Packet} (got : pick cap s = some p) :
    ∃ g ∈ Marginal.layout s, offer cap s g = some p := List.exists_of_findSome?_eq_some got

theorem pick_width {cap : Nat} {s : State} {p : Packet} (got : pick cap s = some p) :
    p.2.length ≤ 1 := by
  obtain ⟨_,_,offerHit⟩ := pick_exact got
  obtain ⟨_,e,l,r,_,_,_,rfl⟩ := offer_exact offerHit
  exact restrictions_length _ e l r

theorem pick_shortens {cap : Nat} {s : State} {p : Packet} (got : pick cap s = some p) :
    (TwoTerminal.outsideRows s.2 p.1).length < s.2.length := by
  obtain ⟨g,_,offerHit⟩ := pick_exact got
  obtain ⟨h,_,_,_,_,_,_,rfl⟩ := offer_exact offerHit
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ h
  have seen := (mem_local.mp hr).1
  have touched := (TwoTerminal.touches_iff g r).mpr (mem_local.mp hr).2
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,seen,by simp [touched]⟩

theorem pick_contract_exact {cap : Nat} {s : State} {ns : Names} {p : Packet}
    (unique : ns.Nodup) (visible : within ns s.1)
    (width : ∀ r ∈ s.2, r.length ≤ 2) (got : pick cap s = some p) :
    Satisfiable (contract ns s p.1 p.2) ↔ Satisfiable s := by
  obtain ⟨g,listed,hit⟩ := pick_exact got
  obtain ⟨_,e,l,r,axis,left,right,rfl⟩ := offer_exact hit
  have scope := CutStream.layout_local listed
  have phase (b t : Bool) (answer : Component.solvePieces cap
      (blockQuery s g [OneBitBranch.pin g e b]) = some t) :
      t = true ↔ LeafFeasible s g e b :=
    (Component.solvePieces_exact (q := blockQuery s g [OneBitBranch.pin g e b])
      (fun r hr => width r (mem_local.mp hr).1) answer).trans
      (OneBitBranch.leafQuery_exact s e b scope)
  refine model_contract unique visible axis scope ?_
  intro b
  cases b
  · exact phase false l left
  · exact phase true r right

theorem tick_shape (cap : Nat) (ns : Names) (p : Stage) (board : Board ns p.1.1) :
    Board ns (tick cap ns p).1.1 ∧ (tick cap ns p).1.1.length ≤ p.1.1.length + 1 ∧
      (tick cap ns p).1.2.Sublist p.1.2 := by
  cases flag : p.2 with
  | true => exact ⟨by simpa [tick,flag] using board,by simp [tick,flag],by simp [tick,flag]⟩
  | false =>
    cases selected : pick cap p.1 with
    | none => exact ⟨by simpa [tick,flag,selected] using board,
       by simp [tick,flag,selected],by simp [tick,flag,selected]⟩
    | some result =>
      have len := projectWith_length ns (p.1.1 ++ result.2) result.1
      have fit := pick_width selected
      simp only [List.length_append] at len
      refine ⟨?_,?_,?_⟩
      · simpa only [tick,flag,selected,Bool.false_eq_true,ite_false,Option.elim_some,contract] using
          projectWith_board ns (p.1.1 ++ result.2) result.1
      · simpa only [tick,flag,selected,Bool.false_eq_true,ite_false,Option.elim_some,contract] using
          len.trans (Nat.add_le_add_left fit p.1.1.length)
      · simpa only [tick,flag,selected,Bool.false_eq_true,ite_false,Option.elim_some,contract,
          TwoTerminal.outsideRows] using
          (List.filter_sublist (l := p.1.2) (p := fun r => !TwoTerminal.touches result.1 r))

theorem tick_exact {cap : Nat} {ns : Names} {p : Stage} (unique : ns.Nodup)
    (board : Board ns p.1.1) (width : ∀ r ∈ p.1.2,r.length ≤ 2) :
    Satisfiable (tick cap ns p).1 ↔ Satisfiable p.1 := by
  cases flag : p.2 with
  | true => simp [tick,flag]
  | false =>
    cases got : pick cap p.1 with
    | none => simp [tick,flag,got]
    | some selected =>
      simpa only [tick,flag,got,Bool.false_eq_true,ite_false,Option.elim_some] using
        pick_contract_exact unique (fun r hr => (board r hr).subset) width got

theorem tick_progress {cap : Nat} {ns : Names} {p : Stage} (next : (tick cap ns p).2 = false) :
    (tick cap ns p).1.2.length < p.1.2.length := by
  cases flag : p.2 with
  | true => simp [tick,flag] at next
  | false =>
    cases got : pick cap p.1 with
    | none => simp [tick,flag,got] at next
    | some selected =>
      simpa only [tick,flag,got,Bool.false_eq_true,ite_false,Option.elim_some,contract]
        using pick_shortens got

private theorem fold_sealed (cap : Nat) (ns : Names) (fuel : CNF Nat) (now : Stage)
    (sealed : now.2 = true) : fuel.foldl (fun p _ => tick cap ns p) now = now := by
  induction fuel with
  | nil => rfl
  | cons row todo ih =>
    simpa only [List.foldl_cons,tick,sealed,ite_true] using ih

private theorem fold_progress (cap : Nat) (ns : Names) (fuel : CNF Nat) (now : Stage)
    (active : (fuel.foldl (fun p _ => tick cap ns p) now).2 = false) :
    (fuel.foldl (fun p _ => tick cap ns p) now).1.2.length + fuel.length ≤ now.1.2.length := by
  induction fuel generalizing now with
  | nil => simp
  | cons row todo ih =>
    have openNext : (tick cap ns now).2 = false := by
      cases h : (tick cap ns now).2
      · rfl
      · rw [List.foldl_cons,fold_sealed cap ns todo _ h,h] at active
        contradiction
    have rem := ih (tick cap ns now) (by simpa only [List.foldl_cons] using active)
    have short := tick_progress openNext
    simp only [List.foldl_cons,List.length_cons]
    omega

theorem close_exhausted (cap : Nat) (s : State) (active : (close cap s).2 = false) :
    (close cap s).1.2 = [] := by
  have progress := fold_progress cap (XORSAT.labels s.1) s.2 (initial s) active
  have bound : (close cap s).1.2.length + s.2.length ≤ s.2.length := progress
  exact List.length_eq_zero_iff.mp (by omega)

private theorem fold_exact (cap : Nat) (ns : Names) (unique : ns.Nodup) (fuel : CNF Nat)
    (now : Stage) (board : Board ns now.1.1) (width : ∀ r ∈ now.1.2, r.length ≤ 2) :
    Satisfiable (fuel.foldl (fun p _ => tick cap ns p) now).1 ↔ Satisfiable now.1 := by
  induction fuel generalizing now with
  | nil => rfl
  | cons row todo ih =>
    have ⟨next,_,kept⟩ := tick_shape cap ns now board
    exact (ih (tick cap ns now) next (fun r hr => width r (kept.subset hr))).trans
      (tick_exact unique board width)

theorem close_exact (cap : Nat) (s : State) (width : ∀ r ∈ s.2,r.length ≤ 2) :
    Satisfiable (close cap s).1 ↔ Satisfiable s :=
  (fold_exact cap (XORSAT.labels s.1) (XORSAT.nodup_labels s.1) s.2 (initial s)
      (AffineRows.normalize_board (XORSAT.labels s.1) s.1) width).trans
    (exists_congr fun a => (AffineRows.normalize_eval s.1 a).and Iff.rfl)

theorem close_width (cap : Nat) (s : State) (width : ∀ r ∈ s.2,r.length ≤ 2) :
    ∀ r ∈ (close cap s).1.2, r.length ≤ 2 := by
  have loop (fuel : CNF Nat) (now : Stage) (board : Board (XORSAT.labels s.1) now.1.1) :
      (fuel.foldl (fun p _ => tick cap (XORSAT.labels s.1) p) now).1.2.Sublist now.1.2 := by
    induction fuel generalizing now with
    | nil => exact List.Sublist.refl _
    | cons r todo ih =>
      have ⟨nb,_,kept⟩ := tick_shape cap _ now board
      exact (ih _ nb).trans kept
  exact fun r hr => width r ((loop s.2 (initial s)
    (AffineRows.normalize_board (XORSAT.labels s.1) s.1)).subset hr)

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases none : (close cap s).1.2.isEmpty = true
  · have bit : XORSAT.solve (close cap s).1.1 = b := by simpa [solveResidual,none] using hit
    have nil : (close cap s).1.2 = [] := List.isEmpty_iff.mp none
    have same : Satisfiable (close cap s).1 ↔ XORSAT.Satisfiable (close cap s).1.1 := by
      constructor
      · rintro ⟨a,ha,_⟩
        exact ⟨a,ha⟩
      · rintro ⟨a,ha⟩
        exact ⟨a,ha,by simp [nil]⟩
    rw [← bit,XORSAT.solve_eq_true_iff]
    exact same.symm.trans (close_exact cap s width)
  · have out : OneBitBranch.solveResidual cap (close cap s).1 = some b := by
      simpa [solveResidual,none] using hit
    exact (OneBitBranch.solveResidual_exact (close_width cap s width) out).trans (close_exact cap s width)

def branch (cap n : Nat) (phase : Bool) (rows : Rows) : Option Bool :=
  solveResidual cap (reduced n phase rows)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if recognized s then
    merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
  else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : recognized s = true
  · have choice : merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,yes,ite_true] using hit
    have each (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (s := reduced (Boundary.header s) t s.1) (formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (out : merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [merge]
    exact (joined (each false) (each true) choice).trans
      (orientations_exact ((recognized_exact s).mp yes)).symm
  · simp [attempt,yes] at hit

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt cap s).orElse fun _ => OneBitBranch.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => OneBitBranch.solveMixed_exact) hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact hit).trans (TwoEdgePaths.image_exact f)

#print axioms offer_exact
#print axioms pick_shortens
#print axioms pick_contract_exact
#print axioms tick_shape
#print axioms tick_exact
#print axioms close_exhausted
#print axioms close_exact
#print axioms close_width
#print axioms solveResidual_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.LeafContraction
