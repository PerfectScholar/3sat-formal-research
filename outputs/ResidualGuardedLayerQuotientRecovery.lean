import ResidualGuardedLayerCutDecode
import ResidualGuardedPrivateBinaryPackets
import ResidualSemanticSupportBinaryQuotient
import ResidualNAESelectorMotif

namespace CanonicalResidual.GuardedLayerCut.QuotientRecovery

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open GuardComponents (Block splitRows)
open TwoNameComponentQuotient (Names)
open CanonicalResidual.LiteralSelector.NAEMotif (sameRow sameRow_eval)
open CanonicalResidual.SemanticSupport
open PhaseJoin
open ParallelBinaryPivotPackets (SplitRow)

set_option maxHeartbeats 450000
set_option maxRecDepth 20000

abbrev Edge := Nat × (Nat × Literal Nat)
abbrev Walk := List Edge × Nat
abbrev Input := GuardComponents.Query

def aliasRows (f : CNF Nat) : CNF Nat := f.filter fun r => r.length == 2

def quotient (f : CNF Nat) : CNF Nat := BinaryQuotient.contract f (BinaryQuotient.edges (aliasRows f))

theorem quotient_sat (f : CNF Nat) : (quotient f).Satisfiable ↔ f.Satisfiable := by
  let es := BinaryQuotient.edges (aliasRows f)
  change CNF.Satisfiable (HornPair.clean (HornPair.quotientWith f es)).dedup ↔ _
  refine (PairComponents.Barrier.dedup_sat _).trans ?_
  rw [show (HornPair.clean (HornPair.quotientWith f es)).Satisfiable ↔
      (HornPair.quotientWith f es).Satisfiable from exists_congr (fun a => by rw [HornPair.clean_eval])]
  apply HornPair.quotientWith_sat
  intro a model e used
  apply BinaryQuotient.edge_core_sound a _ used
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  exact (CNF.eval_eq_true_iff ..).mp model r
    (List.mem_filter.mp (List.mem_filter.mp hr).1).1

def firstLit (r : Clause Nat) : Literal Nat := r.headD (0,false)
def secondLit (r : Clause Nat) : Literal Nat := firstLit r.tail

def portlessUnit (b : Bool) (r : SplitRow) : Bool :=
  r.1.isEmpty && (r.2.length == 1) && ((firstLit r.2).2 == b)

def terminal (b : Bool) (rows : Block) : Nat :=
  (firstLit (((rows.filter (portlessUnit b)).headD ([],[])).2)).1

def edgeShape (r : SplitRow) : Bool :=
  (r.1.length == 1) && (r.2.length == 2) && ((firstLit r.2).2 != (secondLit r.2).2)

def readEdge (r : SplitRow) : Edge :=
  let a := firstLit r.2
  let b := secondLit r.2
  if a.2 then (b.1,a.1,firstLit r.1) else (a.1,b.1,firstLit r.1)

def edges (rows : Block) : List Edge := (rows.filter edgeShape).map readEdge

def nextName (w : Walk) (v : Nat) : Nat :=
  if v == w.2 then w.2
  else (((w.1.filter fun e => e.1 == v).headD (0,w.2,(0,false))).2).1

theorem next_name_source (w : Walk) (v : Nat) :
    nextName w v = w.2 ∨ ∃ e ∈ w.1,nextName w v = e.2.1 := by
  unfold nextName
  split
  · exact Or.inl rfl
  · cases h : w.1.filter (fun e => e.1 == v) with
    | nil => exact Or.inl (by rfl)
    | cons r rest =>
      have present : r ∈ w.1 :=
        (List.mem_filter.mp (show r ∈ w.1.filter _ by rw [h]; exact List.mem_cons_self)).1
      exact Or.inr ⟨r,present,by rfl⟩

def step (w : Walk) (seen : Names) : Names :=
  nextName w (seen.headD w.2) :: seen

def order (es : List Edge) (start stop : Nat) : Names :=
  (((step (es,stop))^[es.length] [start]).reverse).dedup

def guardList (es : List Edge) (v : Nat) : Clause Nat :=
  (es.filter (fun e => e.1 == v)).map (fun e => e.2.2)

def trace (q : Input) : Names × Query :=
  let rows := splitRows q
  let es := edges rows
  let names := order es (terminal true rows) (terminal false rows)
  (names,((names.take (names.length-1)).map (guardList es),(rows.filter fun r => r.2.isEmpty).map Prod.fst))

def renamed (names : Names) (v : Nat) : Nat :=
  if names.contains v then wire (names.idxOf v) else exterior v

theorem renamed_injective (names : Names) : Function.Injective (renamed names) := by
  intro u v same
  by_cases hu : u ∈ names <;> by_cases hv : v ∈ names
  · have pos : names.idxOf u = names.idxOf v := by
      simp only [renamed,List.contains_iff_mem.mpr hu,List.contains_iff_mem.mpr hv,ite_true,wire] at same
      omega
    exact Option.some.inj ((List.getElem?_idxOf hu).symm.trans (pos ▸ List.getElem?_idxOf hv))
  · simp only [renamed,hu,hv,List.contains_iff_mem,ite_true,ite_false,wire,exterior] at same
    omega
  · simp only [renamed,hu,hv,List.contains_iff_mem,ite_true,ite_false,wire,exterior] at same
    omega
  · simp only [renamed,hu,hv,List.contains_iff_mem,ite_false,exterior] at same
    omega

def containsRow (f : CNF Nat) (r : Clause Nat) : Bool := f.any (sameRow r)

def sameFormula (f g : CNF Nat) : Bool := f.all (containsRow g) && g.all (containsRow f)

theorem same_formula_eval {f g : CNF Nat} (hit : sameFormula f g = true) (a : Assignment) :
    f.eval a = true ↔ g.eval a = true := by
  obtain ⟨forward,backward⟩ := Bool.and_eq_true_iff.mp hit
  have copy {p q : CNF Nat} (included : p.all (containsRow q) = true) (model : q.eval a = true) :
      p.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨s,hs,same⟩ := List.any_eq_true.mp (List.all_eq_true.mp included r hr)
    exact (sameRow_eval same a).trans ((CNF.eval_eq_true_iff ..).mp model s hs)
  exact ⟨copy backward,copy forward⟩

def checkTrace (q : Input) (t : Names × Query) : Option Bool :=
  if sameFormula (q.1.relabel (renamed t.1)) (source t.2.1 t.2.2) then GuardedLayerCut.solve t.2 else none

def decideCut (q : Input) : Option Bool := checkTrace q (trace q)

theorem check_trace_exact {q : Input} {t : Names × Query} {b : Bool} (hit : checkTrace q t = some b) :
    b = true ↔ q.1.Satisfiable := by
  unfold checkTrace at hit
  split at hit
  · rename_i matched
    exact (GuardedLayerCut.solve_exact hit).trans
      ((exists_congr fun a => (same_formula_eval matched a).symm).trans
        (CNF.satisfiable_relabel (renamed_injective t.1) q.1))
  · contradiction

theorem cut_exact {q : Input} {b : Bool} (hit : decideCut q = some b) :
    b = true ↔ q.1.Satisfiable := check_trace_exact hit

def locate (f : CNF Nat) : Option Bool :=
  (CoveredPairClosure.candidates f).findSome? (fun s => decideCut (f,s))

theorem locate_exact {f : CNF Nat} {b : Bool} (hit : locate f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨_,_,_,_,ran,_⟩ := List.findSome?_eq_some_iff.mp hit
  exact cut_exact ran

def route (f : CNF Nat) : Option Bool :=
  (locate f).orElse fun _ => locate (quotient f)

theorem route_exact {f : CNF Nat} {b : Bool} (hit : route f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate f with
  | none => exact (locate_exact (by simpa [route,h] using hit)).trans (quotient_sat f)
  | some c =>
    have eq : c = b := by simpa [route,h] using hit
    exact eq ▸ locate_exact h

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  (route f).orElse fun _ => GuardedPrivateBinaryPackets.solveWith cap f

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : route f with
  | none => exact GuardedPrivateBinaryPackets.solve_with_exact (by simpa [solveWith,h] using hit)
  | some c =>
    have eq : c = b := by simpa [solveWith,h] using hit
    exact eq ▸ route_exact h

end CanonicalResidual.GuardedLayerCut.QuotientRecovery
