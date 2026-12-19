import ResidualLinearTwoPinPathNative

namespace CanonicalResidual.LinearTwoPinMinimum.PathSummary.Controls

open Cslib.Logic.PL DistinctSupports
open BinaryTorsoPath (admits)

inductive Mode where
  | ring | port | interior

def left : List Link := [(3,true,false),(4,true,false),(5,true,false)]

def right (mode : Mode) : List Link :=
  let first := match mode with
    | .ring => (false,true)
    | .port => (true,true)
    | .interior => (false,false)
  [(7,first),(6,false,true),(5,false,true)]

def query (mode : Mode) : Arcs := (2,left,right mode)

def body (mode : Mode) : CNF Nat := cycle 2 left (right mode)

def raw (mode : Mode) : CNF Nat :=
  List.zipWith (fun pin r => (pin,true) :: r) [0,1,0,1,0,1] (body mode)

def pins : Clause Nat := twoPins 0 1 false false

private def shapeCheck (f : CNF Nat) : Bool :=
  (f.all fun r => decide (r.length = 3 ∧ (support r).card = 3)) &&
  (f.all fun r => f.all fun s => decide (r = s ∨ ((support r) ∩ (support s)).card ≤ 1))

theorem raw_linear (mode : Mode) : HornPair.LinearThree (raw mode) := by
  have checked : shapeCheck (raw mode) = true := by cases mode <;> decide +kernel
  obtain ⟨widths,overlap⟩ := Bool.and_eq_true_iff.mp checked
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp widths r hr),fun r hr s hs apart =>
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp overlap r hr) s hs)).resolve_left apart⟩

theorem raw_supports (mode : Mode) : (raw mode).map (List.map Prod.fst) = (raw .ring).map (List.map Prod.fst) := by
  cases mode <;> rfl

theorem raw_pinning (mode : Mode) : (raw mode).restrictList pins = body mode := by
  cases mode <;> decide +kernel

theorem no_units (mode : Mode) : SevenDiagrams.hasUnit (raw mode,pins) = false := by
  cases mode <;> decide +kernel

theorem ring_scan : scan (query .ring) = some (some (true,false),some (false,true)) := by decide +kernel

theorem port_scan : scan (query .port) = some (some (true,false),some (true,true)) := by decide +kernel

theorem interior_scan : scan (query .interior) = some (some (true,false),none) := by decide +kernel

theorem ring_relation (a b : Bool) : admits (body .ring) 2 5 a b ↔ a = b :=
  (scan_exact ring_scan a b).symm.trans (by cases a <;> cases b <;> decide)

theorem port_relation (a b : Bool) : admits (body .port) 2 5 a b ↔ a = false :=
  (scan_exact port_scan a b).symm.trans (by cases a <;> cases b <;> decide)

theorem interior_relation (a b : Bool) : admits (body .interior) 2 5 a b ↔ (a,b) ≠ (true,false) :=
  (scan_exact interior_scan a b).symm.trans (by cases a <;> cases b <;> decide)

theorem open_path_relation (a b : Bool) : admits (formula 2 left) 2 5 a b ↔ (a,b) ≠ (true,false) := by
  have exactPath := path_exact (start := 2) (links := left) (by decide +kernel) a b
  exact exactPath.symm.trans (by
    change some (true,false) ≠ some (a,b) ↔ (a,b) ≠ (true,false)
    cases a <;> cases b <;> decide)

theorem adding_port_unit_distinguishes :
    (body .ring ++ [[(2,true)]] : CNF Nat).Satisfiable ∧
    ¬ (body .port ++ [[(2,true)]] : CNF Nat).Satisfiable := by
  constructor
  · exact ⟨fun _ => true,by decide +kernel⟩
  · rintro ⟨a,model⟩
    have accepted : (body .port).eval a = true ∧ a 2 = true := by
      simpa [CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Literal.eval,Bool.and_eq_true] using model
    exact Bool.false_ne_true (((port_relation (a 2) (a 5)).mp ⟨a,accepted.1,rfl,rfl⟩).symm.trans accepted.2)

theorem checked_replacements :
    reduce (query .ring,[[(2,true)]]) = some [[(2,false),(5,true)],[(2,true),(5,false)],[(2,true)]] ∧
    reduce (query .port,[[(2,true)]]) = some [[(2,false),(5,true)],[(2,false),(5,false)],[(2,true)]] ∧
    reduce (query .interior,[[(2,true)]]) = some [[(2,false),(5,true)],[(2,true)]] := by decide +kernel

theorem rejects_exposed_interior : reduce (query .ring,[[(3,true)]]) = none := by decide +kernel

end CanonicalResidual.LinearTwoPinMinimum.PathSummary.Controls
