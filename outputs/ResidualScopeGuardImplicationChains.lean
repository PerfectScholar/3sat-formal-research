import ResidualScopeGuardImplicationTable
import ResidualScopeGuardResolutionChains

/-! Reuse one table for exclusion selection, orientation, ranking and link validation. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationChains

open Cslib.Logic.PL
open GuardAnchorChain (Lit)
open GuardAnchorSelector (Prepared Table selected)
open GuardMatchingQuotient (Aliases aliases expand forbidden)
open GuardMatchingTwoChains (Sides Trial)
open GuardImplicationTable (Oracle build precedes)

abbrev Input := Oracle × List Nat
abbrev Pool := Input × Aliases

def comparable (o : Oracle) (l r : Lit) : Bool := precedes o l r || precedes o r l

def fixed (o : Oracle) (v : Nat) : Bool := comparable o (v,true) (v,false)

def free (p : Input) : List Nat := p.2.filter fun v => !fixed p.1 v

def tag (o : Oracle) (u v : Nat) : Option Bool :=
  if comparable o (u,true) (v,true) then some true
  else if comparable o (u,true) (v,false) then some false else none

def table (p : Input) : Table := p.2.flatMap fun u => p.2.map fun v => ((u,v),tag p.1 u v)

def prepare (p : Input) : Prepared := let ns := free p; (ns,table (p.1,ns))

def pools (p : Input) : Pool := (p,aliases (forbidden (prepare p).2))

def reference (p : Input) : Option Nat := p.2.find? fun v => !fixed p.1 v

def sign (o : Oracle) (ref : Option Nat) (v : Nat) : Bool :=
  ref.elim true (fun u => comparable o (u,true) (v,true))

def orient (p : Input) : Clause Nat := GuardAnchorPolarity.signed p.2 (sign p.1 (reference p))

def rank (o : Oracle) (pool : Clause Nat) (l : Lit) : Nat := (pool.filter (precedes o l)).length

def ranked (p : Oracle × Clause Nat) : List (Lit × Nat) := p.2.map fun l => (l,rank p.1 p.2 l)

def order (p : Oracle × Clause Nat) : Clause Nat := ((ranked p).insertionSort (fun l r => r.2 ≤ l.2)).map Prod.fst

def side (b : Bool) (p : Pool) : Clause Nat :=
  order (p.1.1,orient (p.1.1,selected p.1.2 (expand p.2 (fun _ => b))))

def sides (p : Input) : Sides := let q := pools p; (side false q,side true q)

def checkChain (o : Oracle) (c : Clause Nat) : Bool := (c.zip c.tail).all fun l => precedes o l.1 l.2

def check (p : Oracle × Sides) : Bool := checkChain p.1 p.2.1 && checkChain p.1 p.2.2

def finish (p : CNF Nat × (Oracle × Sides)) : Option Bool :=
  if check p.2 then some (GuardMatchingTwoChains.scan (p.1,p.2.2)) else none

def solve (f : CNF Nat) : Option Bool :=
  let o := build (GuardFactor.frame f)
  finish (f,(o,sides (o,f.distinctVars)))

def solveLearning (f : CNF Nat) : Option Bool := solve (GuardResolutionChains.strengthen f)

section Comparison

variable {b : CNF Nat} (width : ∀ r ∈ b, r.length ≤ 2)
include width

theorem prepare_eq (ns : List Nat) : prepare (build b,ns) = GuardAnchorSelector.prepare (b,ns) := by
  simp [prepare,free,fixed,comparable,table,tag,GuardAnchorSelector.prepare,GuardAnchorSelector.free,
    GuardAnchorSelector.table,GuardAnchorSelector.tag,GuardAnchorPolarity.fixed,GuardAnchorPolarity.comparable,
    GuardImplicationTable.precedes_eq width]

theorem orient_eq (ns : List Nat) : orient (build b,ns) = GuardAnchorPolarity.orient (b,ns) := by
  have signs : sign (build b) = GuardAnchorPolarity.sign b := by
    funext ref v
    cases ref <;> simp [sign,comparable,GuardAnchorPolarity.sign,GuardAnchorPolarity.comparable,GuardImplicationTable.precedes_eq width]
  simp [orient,reference,fixed,comparable,signs,GuardAnchorPolarity.orient,GuardAnchorPolarity.reference,
    GuardAnchorPolarity.fixed,GuardAnchorPolarity.comparable,GuardImplicationTable.precedes_eq width]

theorem order_eq (c : Clause Nat) : order (build b,c) = GuardAnchorOrder.order (b,c) := by
  simp [order,ranked,rank,GuardAnchorOrder.order,GuardAnchorOrder.ranked,GuardAnchorOrder.rank,GuardImplicationTable.precedes_eq width]

theorem checkChain_eq (c : Clause Nat) : checkChain (build b) c = JointPivot.implies (b,GuardAnchorChain.links c) := by
  apply Bool.eq_iff_iff.mpr
  rw [JointPivot.implies_spec _ _ width]
  simp only [checkChain,List.all_eq_true,GuardImplicationTable.precedes_exact width,GuardAnchorOrder.Precedes,
    GuardAnchorChain.links,CNF.eval_map_eq_true_iff]
  constructor
  · intro yes a model l hl
    exact (GuardAnchorOrder.edge_eval l.1 l.2 a).mpr (yes l hl a model)
  · intro yes l hl a model
    exact (GuardAnchorOrder.edge_eval l.1 l.2 a).mp (yes a model l hl)

end Comparison

theorem solve_eq (f : CNF Nat) : solve f = GuardMatchingTwoChains.solve f := by
  have short : ∀ r ∈ GuardFactor.frame f, r.length ≤ 2 := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  unfold solve GuardMatchingTwoChains.solve GuardMatchingTwoChains.finish
  have chains : sides (build (GuardFactor.frame f),f.distinctVars) =
      GuardMatchingTwoChains.sides (GuardMatchingTwoChains.pools f) := by
    simp [sides,side,pools,GuardMatchingTwoChains.sides,GuardMatchingTwoChains.side,GuardMatchingTwoChains.pools,
      prepare_eq short,orient_eq short,order_eq short,GuardAnchorSelector.fromFormula]
  simp [finish,chains,check,checkChain_eq short,GuardMatchingTwoChains.check]

theorem solveLearning_eq (f : CNF Nat) : solveLearning f = GuardResolutionChains.solve f := solve_eq _

theorem solveLearning_exact {f : CNF Nat} {b : Bool} (answer : solveLearning f = some b) : b = true ↔ f.Satisfiable :=
  GuardResolutionChains.solve_exact ((solveLearning_eq f).symm ▸ answer)

end CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationChains
