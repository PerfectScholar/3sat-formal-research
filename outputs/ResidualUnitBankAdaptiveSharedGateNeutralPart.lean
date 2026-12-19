import ResidualBinaryTorsoArticulationNative
import ResidualOneTerminalBatch
import ResidualUnitBankAdaptiveSharedGateNative

/-! A component behind one variable is removable if a private assignment
constructed from primal non-neighbors works at both boundary values. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.NeutralPart

open Cslib.Logic.PL
open TwoTerminal (Names localRows outsideRows)
open BinaryTorsoPath.Articulation (regions region_excludes region_closed)
open OneTerminalBatch (Free)

set_option maxHeartbeats 1700000

abbrev Query := CNF Nat × Nat

def neighbors (rows : CNF Nat) (seed : Nat) : Names := (localRows rows [seed]).distinctVars

def privateBit (near : Names) (seed x : Nat) : Bool := x == seed || !near.contains x

def model (near : Names) (seed root : Nat) (b : Bool) (x : Nat) : Bool :=
  if x == root then b else privateBit near seed x

def check (rows : CNF Nat) (root seed : Nat) : Bool :=
  let near := neighbors rows seed
  rows.eval (model near seed root false) && rows.eval (model near seed root true)

def accepts (q : Query) (area : Names) : Bool := area.any (check (localRows q.1 area) q.2)

def qualified (q : Query) : List Names := (regions q).filter (accepts q)

def areas (f : CNF Nat) : List Names := f.distinctVars.flatMap fun root => qualified (f,root)

def contract (f : CNF Nat) : CNF Nat := outsideRows f (areas f).flatten

theorem mem_neighbors {rows : CNF Nat} {seed x : Nat} :
    x ∈ neighbors rows seed ↔ ∃ r ∈ rows, ∃ a b : Bool, (seed,a) ∈ r ∧ (x,b) ∈ r := by
  constructor
  · intro used
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
    obtain ⟨seen,⟨v,a⟩,lit,on⟩ := TwoTerminal.mem_local.mp hr
    have eq : v = seed := List.mem_singleton.mp on
    subst v
    exact ⟨r,seen,a,b,lit,hb⟩
  · rintro ⟨r,seen,a,b,ha,hb⟩
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr
      ⟨r,TwoTerminal.mem_local.mpr ⟨seen,(seed,a),ha,List.mem_singleton_self seed⟩,b,hb⟩)

theorem check_exact (rows : CNF Nat) (root seed : Nat) : check rows root seed = true ↔
    ∀ b : Bool, rows.eval (model (neighbors rows seed) seed root b) = true := by
  rw [check,Bool.and_eq_true]
  exact ⟨fun ⟨lo,hi⟩ b => by cases b; exact lo; exact hi,fun both => ⟨both false,both true⟩⟩

theorem accepts_free {q : Query} {s : Names} (region : s ∈ regions q) (yes : accepts q s = true) : Free q.1 s := by
  classical
  obtain ⟨seed,_,works⟩ := List.any_eq_true.mp yes
  intro a
  let m := model (neighbors (localRows q.1 s) seed) seed q.2 (a q.2)
  let w (x : Nat) := if x ∈ s then m x else a x
  refine ⟨w,fun x off => by simp [w,off],?_⟩
  have agree (x : Nat) (used : x ∈ (localRows q.1 s).vars) : w x = m x := by
    by_cases eq : x = q.2
    · subst x
      simp [w,m,model,region_excludes region]
    · obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp used
      have within := region_closed region hr hl eq
      simp [w,within]
  exact (CNF.eval_congr agree).trans ((check_exact ..).mp works (a q.2))

theorem area_free {f : CNF Nat} {s : Names} (used : s ∈ areas f) : Free f s := by
  obtain ⟨root,_,found⟩ := List.mem_flatMap.mp used
  obtain ⟨region,yes⟩ := List.mem_filter.mp found
  exact accepts_free region yes

theorem contract_exact (f : CNF Nat) (a : Nat → Bool) :
    (contract f).eval a = true ↔ ∃ b : Nat → Bool,(∀ v ∉ (areas f).flatten,b v = a v) ∧ f.eval b = true :=
  OneTerminalBatch.batch_exact (fun _ => area_free) a

theorem contract_sat (f : CNF Nat) : (contract f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨b,_,model⟩ := (contract_exact f a).mp ok
    exact ⟨b,model⟩
  · rintro ⟨a,ok⟩
    exact ⟨a,(contract_exact f a).mpr ⟨a,fun _ _ => rfl,ok⟩⟩

theorem contract_sublist (f : CNF Nat) : (contract f).Sublist f := List.filter_sublist

def fromPrepared (prepared : CNF Nat) : Option Bool :=
  (leaf prepared).orElse fun _ => SharedGate.run (contract prepared)

def run (f : CNF Nat) : Option Bool := fromPrepared (SharedGate.prepare f.unitPropagate)

theorem run_exact {f : CNF Nat} {b : Bool} (found : run f = some b) : b = true ↔ f.Satisfiable := by
  let prepared := SharedGate.prepare f.unitPropagate
  change (leaf prepared).orElse (fun _ => SharedGate.run (contract prepared)) = some b at found
  have same := (SharedGate.prepare_sat f.unitPropagate).trans (CNF.satisfiable_unitPropagate_iff f)
  cases prior : leaf prepared with
  | none =>
    have new : SharedGate.run (contract prepared) = some b := by simpa [prior] using found
    exact (SharedGate.run_exact new).trans ((contract_sat _).trans same)
  | some a =>
    have eq : a = b := by simpa [prior] using found
    exact eq ▸ (leaf_exact prior).trans same

theorem run_retains {f : CNF Nat} {b : Bool} (found : SharedGate.run f = some b) : run f = some b := by
  change leaf (SharedGate.prepare f.unitPropagate) = some b at found
  simp [run,fromPrepared,found]

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.NeutralPart
