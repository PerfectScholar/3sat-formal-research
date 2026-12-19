import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedObstruction
import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (Names localRows outsideRows)
open Joint (Arm qry prepare table normalize carrier outsideBoard localBoard)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def matchProfile (p : Pins) (arms : List Arm) : Option Board :=
  let low := table p arms false
  let high := table p arms true
  if low = high then encode p low else none

theorem match_data {p : Pins} {arms : List Arm} {code : Board}
    (found : matchProfile p arms = some code) :
    table p arms false = table p arms true ∧ encode p (table p arms false) = some code := by
  by_cases same : table p arms false = table p arms true
  · exact ⟨same,by simpa only [matchProfile,same,ite_true] using found⟩
  · simp [matchProfile,same] at found

def install (j : Job) (xs : Names) (code : Board) : Board :=
  let out := outsideBoard j.1 xs
  (out.1 ++ code.1,out.2 ++ code.2)

def acceptCode (j : Job) (xs : Names) (code : Board) : Option Board :=
  if code.2.length < (localRows j.1.2 xs).length then some (install j xs code) else none

def inspectChosen (j : Job) (ns : List Names) : Option Board :=
  if ordered j.2 then
    (matchProfile j.2 (prepare j ns)).bind (acceptCode j (privateNames ns))
  else none

def inspect (j : Job) : Option Board := inspectChosen j (selected (qry j))

theorem inspect_data {j : Job} {t : Board} (found : inspect j = some t) :
    let ns := selected (qry j)
    let xs := privateNames ns
    ordered j.2 = true ∧ ∃ code, matchProfile j.2 (prepare j ns) = some code ∧
      code.2.length < (localRows j.1.2 xs).length ∧ t = install j xs code := by
  dsimp
  cases sorted : ordered j.2
  · simp [inspect,inspectChosen,sorted] at found
  · cases eq : matchProfile j.2 (prepare j (selected (qry j))) with
    | none => simp [inspect,inspectChosen,sorted,eq] at found
    | some code =>
      by_cases lower : code.2.length < (localRows j.1.2 (privateNames (selected (qry j)))).length
      · exact ⟨rfl,code,rfl,lower,by simpa [inspect,inspectChosen,sorted,eq,acceptCode,lower] using found.symm⟩
      · simp [inspect,inspectChosen,sorted,eq,acceptCode,lower] at found

theorem nae_append (f g : Formula) (a : Nat → Bool) :
    (f ++ g).evalNAE a = true ↔ f.evalNAE a = true ∧ g.evalNAE a = true := by
  simp only [models_iff,List.forall_mem_append]

theorem install_holds (j : Job) (xs : Names) (code : Board) (a : Nat → Bool) :
    Holds (install j xs code) a ↔ Holds (outsideBoard j.1 xs) a ∧ Holds code a := by
  simp only [Holds,install,AffineSystem.Holds,List.forall_mem_append,nae_append]
  tauto

theorem inspect_exact {j : Job} {t : Board} (found : inspect j = some t) (a : Nat → Bool) :
    Holds t a ↔ ∃ b : Nat → Bool,
      (∀ x ∉ privateNames (selected (qry j)), b x = a x) ∧ Holds j.1 b := by
  obtain ⟨sorted,code,built,_,rfl⟩ := inspect_data found
  let xs := privateNames (selected (qry j))
  obtain ⟨same,decoded⟩ := match_data built
  have global : table j.2 (prepare j (selected (qry j))) false =
      table j.2 (prepare j (selected (qry j))) (a j.2.1) := by
    cases h : a j.2.1
    · rfl
    · exact same
  have part : Holds code a ↔ ∃ b : Nat → Bool, (∀ x ∉ xs, b x = a x) ∧ Holds (localBoard j.1 xs) b :=
    by rw [encode_exact decoded a,global]; exact Joint.table_projects sorted a
  rw [install_holds,part]
  constructor
  · rintro ⟨outer,b,off,inner⟩
    exact ⟨b,off,(Joint.board_split ..).mpr ⟨inner,(Joint.outside_agrees off).mpr outer⟩⟩
  · rintro ⟨b,off,model⟩
    obtain ⟨inside,outside⟩ := (Joint.board_split j.1 xs b).mp model
    exact ⟨(Joint.outside_agrees off).mp outside,b,off,inside⟩

theorem inspect_sat {j : Job} {t : Board} (found : inspect j = some t) : BoardSat t ↔ BoardSat j.1 := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,source⟩ := (inspect_exact found a).mp model
    exact ⟨b,source⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(inspect_exact found a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

theorem raw_partition_length (f : Formula) (xs : Names) :
    (localRows f xs).length + (outsideRows f xs).length = f.length := by
  simpa [localRows,outsideRows,List.countP_eq_length_filter] using
    (List.length_eq_countP_add_countP (l := f) (TwoTerminal.touches xs)).symm

theorem inspect_progress {j : Job} {t : Board} (found : inspect j = some t) :
    t.2.length < j.1.2.length := by
  obtain ⟨_,code,_,lower,rfl⟩ := inspect_data found
  simp only [install,outsideBoard,List.length_append]
  have bound := raw_partition_length j.1.2 (privateNames (selected (qry j)))
  omega

def scan (s : Board) : Option Board :=
  (quadruples s.2).findSome? (fun p => inspect (s,p))

def step (s : Board) : Option Board := scan (normalize s)

theorem step_cases {s t : Board} (found : step s = some t) :
    ∃ p ∈ quadruples s.2, inspect (normalize s,p) = some t := List.exists_of_findSome?_eq_some found

theorem step_sat {s t : Board} (found : step s = some t) : BoardSat t ↔ BoardSat s := by
  obtain ⟨_,_,hit⟩ := step_cases found
  exact (inspect_sat hit).trans (Joint.normalize_sat s)

theorem step_bounds {s t : Board} (found : step s = some t) :
    t.2.length < s.2.length ∧ t.1.length ≤ s.1.length+16 ∧
      (∀ e ∈ t.1, e.vars.length ≤ max 4 (XORSAT.labels s.1).length ∧ e.vars ⊆ (carrier s).vars) ∧
      ∀ r ∈ t.2, (r ∈ s.2 ∨ r.length = 3) ∧ r.map Prod.fst ⊆ s.2.vars := by
  obtain ⟨p,listed,hit⟩ := step_cases found
  have less := inspect_progress hit
  obtain ⟨_,code,checked,_,rfl⟩ := inspect_data hit
  obtain ⟨nEq,_,eqs,raw⟩ := encode_size (match_data checked).2
  have live := quadruples_live listed
  have prior : (outsideBoard (normalize s) (privateNames (selected (qry (normalize s,p))))).1.Sublist
      (normalize s).1 := List.filter_sublist
  have capacity : _ ≤ s.1.length := prior.length_le.trans (AffineRows.project_length ..)
  refine ⟨less,?_,fun e used => ?_,fun r used => ?_⟩
  · simp only [install,List.length_append]
    omega
  · change e ∈ (outsideBoard ..).1 ++ code.1 at used
    rcases List.mem_append.mp used with old | fresh
    · have held := prior.subset old
      have support := AffineRows.project_board s.1 (Joint.affineOnly s) e held
      exact ⟨support.length_le.trans (Nat.le_max_right _ _),fun _ hx =>
        Joint.carrier_vars.mpr (.inr (support.subset hx))⟩
    · exact ⟨(eqs e fresh).1.trans (Nat.le_max_left _ _),fun _ hx =>
        Joint.carrier_vars.mpr (.inl (live ((eqs e fresh).2 hx)))⟩
  · change r ∈ (outsideRows ..) ++ code.2 at used
    rcases List.mem_append.mp used with old | fresh
    · have kept : r ∈ s.2 := (List.mem_filter.mp old).1
      refine ⟨.inl kept,fun x hx => ?_⟩
      obtain ⟨l,inRow,rfl⟩ := List.mem_map.mp hx
      exact CNF.mem_vars.mpr ⟨r,kept,l.2,inRow⟩
    · exact ⟨.inr (raw r fresh).1,fun _ hx => live ((raw r fresh).2 hx)⟩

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
#print axioms inspect_progress
#print axioms step_bounds
#print axioms close_sat
#print axioms close_terminal

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed
