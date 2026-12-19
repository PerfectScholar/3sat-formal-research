import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryJointProfile

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (localRows outsideRows)
open FourBoundary (privateNames quadruples)
open FourBoundary.Affine (Board BoardSat)
open FourBoundary.Affine.Joint (carrier outsideBoard localBoard)
open FourBoundary.Affine.Joint.Mixed (StepBudget)

set_option maxRecDepth 22000
set_option maxHeartbeats 7600000

def extensions (f : Formula) (p : FourBoundary.Pins) : List Names :=
  (f.distinctVars.filter fun v => decide (p.2.2.2 < v)).map (fun v => FourBoundary.pinNames p ++ [v])

def quintuples (f : Formula) : List Names := (quadruples f).flatMap (extensions f)

theorem quintuples_live {f : Formula} {ports : Names} (listed : ports ∈ quintuples f) : ports ⊆ f.vars := by
  obtain ⟨p,base,ext⟩ := List.mem_flatMap.mp listed
  obtain ⟨v,added,rfl⟩ := List.mem_map.mp ext
  have old := FourBoundary.quadruples_live base
  have fresh := CNF.mem_distinctVars.mp (List.mem_filter.mp added).1
  intro x live
  rcases List.mem_append.mp live with prior | last
  · exact old prior
  · exact (List.mem_singleton.mp last).symm ▸ fresh

def worthwhile (s : Board) (xs : Names) : Bool :=
  decide (3 < (localRows s.2 xs).length) && decide (2 ≤ xs.length)

def replace (s : Board) (xs : Names) (out : Result) : Board :=
  let far := outsideBoard s xs
  (far.1,far.2 ++ out.2)

theorem replace_holds (s : Board) (xs : Names) (out : Result) (a : Nat → Bool) :
    FourBoundary.Affine.Joint.Holds (replace s xs out) a ↔
      FourBoundary.Affine.Joint.Holds (outsideBoard s xs) a ∧ out.2.evalNAE a = true := by
  simp only [replace,FourBoundary.Affine.Joint.Holds,FourBoundary.Affine.Joint.Mixed.nae_append,and_assoc]

def inspectPrepared (q : Query) (xs : Names) (arms : List Arm) : Option Board :=
  let low := table q.2 arms false
  let high := table q.2 arms true
  if low = high then (compile (q.2,xs,low)).map (replace q.1 xs) else none

def inspectChosen (q : Query) (ns : List Names) : Option Board :=
  let xs := privateNames ns
  if worthwhile q.1 xs then inspectPrepared q xs (prepare q.1 ns) else none

def inspect (q : Query) : Option Board := inspectChosen q (selected q)

theorem inspect_data {q : Query} {t : Board} (found : inspect q = some t) :
    let ns := selected q
    let xs := privateNames ns
    let arms := prepare q.1 ns
    (3 < (localRows q.1.2 xs).length) ∧ table q.2 arms false = table q.2 arms true ∧
      ∃ out, compile (q.2,xs,table q.2 arms false) = some out ∧ t = replace q.1 xs out := by
  dsimp
  by_cases ready : worthwhile q.1 (privateNames (selected q)) = true
  · have smaller : (3 < (localRows q.1.2 (privateNames (selected q))).length) ∧
        2 ≤ (privateNames (selected q)).length := by simpa [worthwhile] using ready
    by_cases same : table q.2 (prepare q.1 (selected q)) false = table q.2 (prepare q.1 (selected q)) true
    · have mapped : (compile (q.2,privateNames (selected q),table q.2 (prepare q.1 (selected q)) false)).map
        (replace q.1 (privateNames (selected q))) = some t := by
        simpa only [inspect,inspectChosen,inspectPrepared,ready,same,ite_true] using found
      obtain ⟨out,valid,rfl⟩ := Option.map_eq_some_iff.mp mapped
      exact ⟨smaller.1,same,out,valid,rfl⟩
    · simp only [inspect,inspectChosen,inspectPrepared,ready,same,ite_true,ite_false,reduceCtorEq] at found
  · simp only [inspect,inspectChosen,ready,ite_false,reduceCtorEq] at found

theorem inspect_exact {q : Query} {t : Board} (found : inspect q = some t) (a : Nat → Bool) :
    let xs := privateNames (selected q)
    Extends t xs a ↔ Extends q.1 xs a := by
  obtain ⟨_,same,out,built,rfl⟩ := inspect_data found
  let xs := privateNames (selected q)
  have five := (compile_data built).1
  have localPart (b : Nat → Bool) :
      phase q.2 b ∈ table q.2 (prepare q.1 (selected q)) false ↔
        Extends (localBoard q.1 xs) xs b := by
    have side : table q.2 (prepare q.1 (selected q)) false =
        table q.2 (prepare q.1 (selected q)) (b (pin q.2 0)) := by
      cases h : b (pin q.2 0)
      · rfl
      · exact same
    rw [side]
    exact table_projects five b
  constructor
  · rintro ⟨b,off,model⟩
    obtain ⟨far,ok⟩ := (replace_holds ..).mp model
    have profile := (compile_exact built b).mpr ⟨b,fun _ _ => rfl,ok⟩
    obtain ⟨c,localOff,here⟩ := (localPart b).mp profile
    exact ⟨c,fun x hx => (localOff x hx).trans (off x hx),
      (FourBoundary.Affine.Joint.board_split ..).mpr
        ⟨here,(FourBoundary.Affine.Joint.outside_agrees localOff).mpr far⟩⟩
  · rintro ⟨b,off,model⟩
    obtain ⟨here,far⟩ := (FourBoundary.Affine.Joint.board_split q.1 xs b).mp model
    have profile := (localPart a).mpr ⟨b,off,here⟩
    obtain ⟨c,remaining,valid⟩ := (compile_exact built a).mp profile
    have reused := (compile_resources built).2.2.1
    have outside (x : Nat) (notLocal : x ∉ xs) : c x = a x :=
      remaining x (fun atAux => notLocal ((reused x atAux).1))
    have keep := (FourBoundary.Affine.Joint.outside_agrees off).mp far
    exact ⟨c,outside,(replace_holds ..).mpr
      ⟨(FourBoundary.Affine.Joint.outside_agrees outside).mpr keep,valid⟩⟩

theorem inspect_sat {q : Query} {t : Board} (found : inspect q = some t) :
    BoardSat t ↔ BoardSat q.1 := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,good⟩ := (inspect_exact found a).mp ⟨a,fun _ _ => rfl,model⟩
    exact ⟨b,good⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,good⟩ := (inspect_exact found a).mpr ⟨a,fun _ _ => rfl,model⟩
    exact ⟨b,good⟩

def scan (s : Board) : Option Board := (quintuples s.2).findSome? (fun ports => inspect (s,ports))

def wideStep (s : Board) : Option Board := scan (FourBoundary.Affine.Joint.normalize s)

theorem wideStep_cases {s t : Board} (found : wideStep s = some t) :
    ∃ ports ∈ quintuples s.2, inspect (FourBoundary.Affine.Joint.normalize s,ports) = some t := List.exists_of_findSome?_eq_some found

theorem wideStep_sat {s t : Board} (found : wideStep s = some t) : BoardSat t ↔ BoardSat s := by
  obtain ⟨_,_,checked⟩ := wideStep_cases found
  exact (inspect_sat checked).trans (FourBoundary.Affine.Joint.normalize_sat s)

theorem emitted_names {ports : Names} {u v : Nat} {p : Phase} (five : ports.length = 5)
    {r : Clause Nat} (used : r ∈ emit ports u v p) : r.map Prod.fst ⊆ [u,v] ++ ports := by
  have label (i : Nat) (atPin : i < 5) : pin ports i ∈ ports := by
    have bound : i < ports.length := by simpa [five] using atPin
    simpa only [pin,List.getElem?_eq_getElem bound,Option.getD_some] using
      (List.getElem_mem (l := ports) (n := i) bound)
  simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;>
    simp [List.cons_subset,label]

theorem wideStep_bounds {s t : Board} (found : wideStep s = some t) : StepBudget s t := by
  obtain ⟨ports,listed,checked⟩ := wideStep_cases found
  obtain ⟨less,_,out,built,rfl⟩ := inspect_data checked
  let xs := privateNames (selected (FourBoundary.Affine.Joint.normalize s,ports))
  obtain ⟨_,_,reused,three,width⟩ := compile_resources built
  have terminal := quintuples_live listed
  have live (x : Nat) (inside : x ∈ xs) : x ∈ s.2.vars := by
    have fromCarrier := (selected_private (q := (FourBoundary.Affine.Joint.normalize s,ports))
      (fun _ seen => (List.mem_filter.mp seen).1) inside).1
    rcases FourBoundary.Affine.Joint.carrier_vars.mp fromCarrier with inRaw | inEq
    · exact inRaw
    · exact FourBoundary.Affine.Joint.normalize_labels inEq
  have outNames {r : Clause Nat} (used : r ∈ out.2) : r.map Prod.fst ⊆ s.2.vars := by
    obtain ⟨five,_,u,v,hole,_,_,eq⟩ := compile_data built
    have labels : r.map Prod.fst ⊆ [u,v] ++ ports := by
      rw [eq] at used
      exact emitted_names five used
    intro x inRow
    rcases List.mem_append.mp (labels inRow) with aux | outer
    · exact live x (reused x (by simpa only [eq] using aux)).1
    · exact terminal outer
  have prior : (outsideBoard (FourBoundary.Affine.Joint.normalize s) xs).1.Sublist (FourBoundary.Affine.Joint.normalize s).1 := List.filter_sublist
  have capacity : _ ≤ s.1.length := prior.length_le.trans (AffineRows.project_length ..)
  refine ⟨?_,capacity.trans (by omega),fun e used => ?_,fun r used => ?_⟩
  · have partition := FourBoundary.Affine.Joint.Mixed.raw_partition_length s.2 xs
    change 3 < (localRows s.2 xs).length at less
    change ((outsideRows s.2 xs) ++ out.2).length < s.2.length
    rw [List.length_append,three]
    omega
  · have kept := prior.subset used
    have support := AffineRows.project_board s.1 (FourBoundary.Affine.Joint.affineOnly s) e kept
    exact ⟨support.length_le.trans (Nat.le_max_right _ _),fun _ hx =>
      FourBoundary.Affine.Joint.carrier_vars.mpr (.inr (support.subset hx))⟩
  · change r ∈ outsideRows s.2 xs ++ out.2 at used
    rcases List.mem_append.mp used with old | added
    · have keeps : r ∈ s.2 := (List.mem_filter.mp old).1
      refine ⟨.inl keeps,fun x seen => ?_⟩
      obtain ⟨l,live,rfl⟩ := List.mem_map.mp seen
      exact CNF.mem_vars.mpr ⟨r,keeps,l.2,live⟩
    · exact ⟨.inr (width r added),outNames added⟩

def step (s : Board) : Option Board :=
  (wideStep s).orElse (fun _ => FourBoundary.Affine.Joint.Mixed.Aux.step s)

theorem step_sat {s t : Board} (found : step s = some t) : BoardSat t ↔ BoardSat s := by
  cases h : wideStep s with
  | none => exact FourBoundary.Affine.Joint.Mixed.Aux.step_sat (by simpa [step,h] using found)
  | some next =>
    have eq : next = t := by simpa [step,h] using found
    exact wideStep_sat (h.trans (congrArg some eq))

theorem step_bounds {s t : Board} (found : step s = some t) : StepBudget s t := by
  cases h : wideStep s with
  | none => exact FourBoundary.Affine.Joint.Mixed.Aux.step_bounds (by simpa [step,h] using found)
  | some next =>
    have eq : next = t := by simpa [step,h] using found
    exact wideStep_bounds (h.trans (congrArg some eq))

def tick (s : Board) : Board := (step s).getD s

def run (s : Board) : Nat → Board
  | 0 => s
  | k+1 => match step s with
    | none => s
    | some t => run t k

def close (s : Board) : Board := run s s.2.length

theorem run_agrees (k : Nat) (s : Board) : run s k = tick^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | none =>
      have fixed : tick s = s := by simp [tick,h]
      simp [run,h,Function.iterate_fixed fixed]
    | some t =>
      rw [Function.iterate_succ_apply]
      simpa only [run,tick,h,Option.getD_some] using ih t

theorem run_sat (k : Nat) (s : Board) : BoardSat (run s k) ↔ BoardSat s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | none => simp [run,h]
    | some t => simpa [run,h,ih] using step_sat h

theorem close_sat (s : Board) : BoardSat (close s) ↔ BoardSat s := run_sat s.2.length s

theorem run_terminal (k : Nat) (s : Board) (enough : s.2.length ≤ k) : step (run s k) = none := by
  induction k generalizing s with
  | zero =>
    cases h : step s with
    | none => exact h
    | some t => exact (by have less := (step_bounds h).1; omega : False).elim
  | succ k ih =>
    cases h : step s with
    | none => simp [run,h]
    | some t => simpa only [run,h] using ih t (by have less := (step_bounds h).1; omega)

theorem close_terminal (s : Board) : step (close s) = none := run_terminal _ _ le_rfl

#print axioms inspect_exact
#print axioms wideStep_bounds
#print axioms step_sat
#print axioms step_bounds
#print axioms close_sat
#print axioms close_terminal

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
