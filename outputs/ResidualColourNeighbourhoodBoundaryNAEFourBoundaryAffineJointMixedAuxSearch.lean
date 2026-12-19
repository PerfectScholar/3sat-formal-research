import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedAux
import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedSearch

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open TwoTerminal (Names localRows outsideRows)
open Joint (Arm qry prepare table normalize carrier outsideBoard localBoard)
open Mixed (install acceptCode)

set_option maxRecDepth 21000
set_option maxHeartbeats 6700000

def matchProfile (p : Pins) (u : Nat) (arms : List Arm) : Option Board :=
  let low := table p arms false
  let high := table p arms true
  if low = high then encode p u low else none

theorem match_data {p : Pins} {u : Nat} {arms : List Arm} {code : Board}
    (found : matchProfile p u arms = some code) :
    table p arms false = table p arms true ∧ encode p u (table p arms false) = some code := by
  by_cases same : table p arms false = table p arms true
  · exact ⟨same,by simpa only [matchProfile,same,ite_true] using found⟩
  · simp [matchProfile,same] at found

theorem match_complete {p : Pins} {u : Nat} {arms : List Arm} :
    (∃ code, matchProfile p u arms = some code) ↔
      table p arms false = table p arms true := by
  constructor
  · rintro ⟨code,found⟩
    exact (match_data found).1
  · intro agree
    obtain ⟨code,found⟩ := encode_complete p u (table p arms false)
    exact ⟨code,by simpa only [matchProfile,agree,ite_true] using found⟩

def inspectWith (j : Job) (ns : List Names) (u : Nat) : Option Board :=
  (matchProfile j.2 u (prepare j ns)).bind (acceptCode j (privateNames ns))

def inspectChosen (j : Job) (ns : List Names) : Option Board :=
  if ordered j.2 then ((privateNames ns).head?).bind (inspectWith j ns) else none

def inspect (j : Job) : Option Board := inspectChosen j (selected (qry j))

theorem inspect_data {j : Job} {t : Board} (found : inspect j = some t) :
    let ns := selected (qry j)
    let xs := privateNames ns
    ordered j.2 = true ∧ ∃ u ∈ xs, ∃ code, matchProfile j.2 u (prepare j ns) = some code ∧
      code.2.length < (localRows j.1.2 xs).length ∧ t = install j xs code := by
  dsimp
  cases sorted : ordered j.2
  · simp [inspect,inspectChosen,sorted] at found
  · cases named : (privateNames (selected (qry j))).head? with
    | none => simp [inspect,inspectChosen,sorted,named] at found
    | some u =>
      have inside : u ∈ privateNames (selected (qry j)) := by
        cases hn : privateNames (selected (qry j)) with
        | nil => simp [hn] at named
        | cons h rest =>
          have same : h = u := by simpa [hn] using named
          simpa only [hn,← same] using (List.mem_cons_self (a := h) (l := rest))
      cases eq : matchProfile j.2 u (prepare j (selected (qry j))) with
      | none => simp [inspect,inspectChosen,inspectWith,sorted,named,eq] at found
      | some code =>
        by_cases lower : code.2.length < (localRows j.1.2 (privateNames (selected (qry j)))).length
        · exact ⟨rfl,u,inside,code,eq,lower,by
            simpa [inspect,inspectChosen,inspectWith,sorted,named,eq,acceptCode,lower] using found.symm⟩
        · simp [inspect,inspectChosen,inspectWith,sorted,named,eq,acceptCode,lower] at found

theorem live_aux {j : Job} {u : Nat} (inside : u ∈ privateNames (selected (qry j))) :
    u ∈ (carrier j.1).vars ∧ u ∉ pinNames j.2 :=
  selected_private (fun _ seen => (List.mem_filter.mp seen).1) inside

theorem fill_agrees {xs : Names} {u : Nat} (inside : u ∈ xs) (a : Nat → Bool) (bit : Bool) :
    ∀ x ∉ xs, fill a u bit x = a x := by
  intro x outside
  have ne : x ≠ u := fun eq => outside (eq.symm ▸ inside)
  simp [fill,ne]

def Extends (s : Board) (xs : Names) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, (∀ x ∉ xs, b x = a x) ∧ Holds s b

theorem inspect_exact {j : Job} {t : Board} (found : inspect j = some t) (a : Nat → Bool) :
    let xs := privateNames (selected (qry j))
    Extends t xs a ↔ Extends j.1 xs a := by
  obtain ⟨sorted,u,inside,code,built,_,rfl⟩ := inspect_data found
  let xs := privateNames (selected (qry j))
  have off := (live_aux inside).2
  obtain ⟨same,decoded⟩ := match_data built
  have part (b : Nat → Bool) : phase j.2 b ∈ table j.2 (prepare j (selected (qry j))) false ↔
      Extends (localBoard j.1 xs) xs b := by
    have exactPick : table j.2 (prepare j (selected (qry j))) false =
        table j.2 (prepare j (selected (qry j))) (b j.2.1) := by
      cases h : b j.2.1
      · rfl
      · exact same
    rw [exactPick]
    exact Joint.table_projects sorted b
  constructor
  · rintro ⟨b,offb,model⟩
    obtain ⟨outer,shape⟩ := (Mixed.install_holds ..).mp model
    have refill : fill b u (b u) = b := by
      funext x
      by_cases eq : x = u
      · simp [fill,eq]
      · simp [fill,eq]
    have profile := (encode_exact off decoded b).mp ⟨b u,refill.symm ▸ shape⟩
    obtain ⟨d,offd,inner⟩ := (part b).mp profile
    exact ⟨d,fun x hx => (offd x hx).trans (offb x hx),
      (Joint.board_split ..).mpr ⟨inner,(Joint.outside_agrees offd).mpr outer⟩⟩
  · rintro ⟨b,offb,model⟩
    obtain ⟨inner,outer⟩ := (Joint.board_split j.1 xs b).mp model
    have profile := (part a).mpr ⟨b,offb,inner⟩
    obtain ⟨bit,shape⟩ := (encode_exact off decoded a).mpr profile
    have offNew := fill_agrees inside a bit
    have keep := (Joint.outside_agrees offb).mp outer
    exact ⟨_,offNew,(Mixed.install_holds ..).mpr ⟨(Joint.outside_agrees offNew).mpr keep,shape⟩⟩

theorem inspect_sat {j : Job} {t : Board} (found : inspect j = some t) : BoardSat t ↔ BoardSat j.1 := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,source⟩ := (inspect_exact found a).mp ⟨a,fun _ _ => rfl,model⟩
    exact ⟨b,source⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,target⟩ := (inspect_exact found a).mpr ⟨a,fun _ _ => rfl,model⟩
    exact ⟨b,target⟩

def scan (s : Board) : Option Board := (quadruples s.2).findSome? (fun p => inspect (s,p))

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
  obtain ⟨_,u,usedAux,code,checked,lower,rfl⟩ := inspect_data hit
  let xs := privateNames (selected (qry (normalize s,p)))
  obtain ⟨nEq,_,eqs,raw⟩ := encode_size (match_data checked).2
  have live := quadruples_live listed
  have auxLive : u ∈ s.2.vars := by
    rcases Joint.carrier_vars.mp (live_aux usedAux).1 with inRaw | inEq
    · exact inRaw
    · exact Joint.normalize_labels inEq
  have prior : (outsideBoard (normalize s) xs).1.Sublist (normalize s).1 := List.filter_sublist
  have capacity : _ ≤ s.1.length := prior.length_le.trans (AffineRows.project_length ..)
  refine ⟨?_,?_,fun e used => ?_,fun r used => ?_⟩
  · have partition := Mixed.raw_partition_length s.2 xs
    change code.2.length < (localRows s.2 xs).length at lower
    change ((outsideRows s.2 xs) ++ code.2).length < s.2.length
    rw [List.length_append]
    omega
  · change ((outsideBoard (normalize s) xs).1 ++ code.1).length ≤ s.1.length + 16
    rw [List.length_append]
    omega
  · change e ∈ (outsideBoard (normalize s) xs).1 ++ code.1 at used
    rcases List.mem_append.mp used with old | fresh
    · have held := prior.subset old
      have support := AffineRows.project_board s.1 (Joint.affineOnly s) e held
      exact ⟨support.length_le.trans (Nat.le_max_right _ _),fun _ hx =>
        Joint.carrier_vars.mpr (.inr (support.subset hx))⟩
    · exact ⟨(eqs e fresh).1.trans (Nat.le_max_left _ _),fun _ hx =>
        Joint.carrier_vars.mpr (.inl (live ((eqs e fresh).2 hx)))⟩
  · change r ∈ (outsideRows s.2 xs) ++ code.2 at used
    rcases List.mem_append.mp used with old | fresh
    · have kept : r ∈ s.2 := (List.mem_filter.mp old).1
      refine ⟨.inl kept,fun x hx => ?_⟩
      obtain ⟨l,inRow,rfl⟩ := List.mem_map.mp hx
      exact CNF.mem_vars.mpr ⟨r,kept,l.2,inRow⟩
    · refine ⟨.inr (raw r fresh).1,fun x hx => ?_⟩
      rcases List.mem_cons.mp ((raw r fresh).2 hx) with same | atPin
      · exact same ▸ auxLive
      · exact live atPin

def run (s : Board) : Nat → Board
  | 0 => s
  | k+1 => match step s with
    | none => s
    | some t => run t k

def close (s : Board) : Board := run s s.2.length

theorem run_agrees (k : Nat) (s : Board) : run s k = (fun t => (step t).getD t)^[k] s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases h : step s with
    | none =>
      have fixed : (fun t => (step t).getD t) s = s := by simp [h]
      rw [run,h]
      exact (Function.iterate_fixed (f := fun t => (step t).getD t) fixed (k+1)).symm
    | some t =>
      rw [Function.iterate_succ_apply]
      simpa only [run,h,Option.getD_some] using ih t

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

#print axioms match_complete
#print axioms inspect_exact
#print axioms step_sat
#print axioms step_bounds
#print axioms close_sat
#print axioms close_terminal

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux
