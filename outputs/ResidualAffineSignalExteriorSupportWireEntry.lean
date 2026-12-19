import ResidualAffineSignalExteriorSupportWires

namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.WireEntry

open Cslib Cslib.Logic.PL Cslib.Complexity PhaseJoin
open FreeProjection (Formula)
open TwoTerminal (Names localRows outsideRows touches touches_iff)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 7400
set_option maxHeartbeats 3400000

def row (s : State) : AffineEquation Nat := s.1.headD ⟨[],false⟩

def orient (r : Clause Nat) : Clause Nat := if (r.headD (0,false)).2 then r.reverse else r

def endpoints (r : Clause Nat) : Edge := ((r.headD (0,false)).1,(r.tail.headD (0,false)).1)

def rows (s : State) : CNF Nat := (localRows s.2 (row s).vars).map orient

def source (s : State) : Wires.Source := (outsideRows s.2 (row s).vars,(rows s).map endpoints)

def compares (q : Names × Names) : Bool := (q.1.dedup == q.1) &&
  (q.1.all q.2.contains && q.2.all q.1.contains)

def recognize (s : State) : Option Wires.Source :=
  let q := source s
  if s.1.length == 1 && ((row s).rhs && (compares ((row s).vars,Wires.locals q) && (rows s == q.2.map Wires.link)))
  then some q else none

theorem orient_eval (r : Clause Nat) (a : Nat → Bool) : (orient r).eval a = r.eval a := by
  apply Bool.eq_iff_iff.mpr
  unfold orient
  split
  · simp [Clause.eval_eq_true_iff]
  · rfl

private theorem partition_eval (f : CNF Nat) (ns : Names) (a : Nat → Bool) :
    (outsideRows f ns ++ (localRows f ns).map orient).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_append,Bool.and_eq_true,CNF.eval_eq_true_iff,List.forall_mem_map,orient_eval]
  constructor
  · intro both r used
    cases h : touches ns r
    · exact both.1 r (List.mem_filter.mpr ⟨used,by rw [h]; rfl⟩)
    · exact both.2 r (List.mem_filter.mpr ⟨used,h⟩)
  · exact fun valid => ⟨fun r hr => valid r (List.mem_filter.mp hr).1,fun r hr => valid r (List.mem_filter.mp hr).1⟩

theorem recognize_exact {s : State} {q : Wires.Source} (found : recognize s = some q) (good : Wires.Ready q)
    (a : Nat → Bool) : Model (Wires.input q) a ↔ Model s a := by
  dsimp only [recognize] at found
  split at found
  · rename_i match_
    have same : source s = q := Option.some.inj found
    obtain ⟨one,tail⟩ := Bool.and_eq_true_iff.mp match_
    obtain ⟨odd,rest⟩ := Bool.and_eq_true_iff.mp tail
    obtain ⟨comp,forms⟩ := Bool.and_eq_true_iff.mp rest
    have only : s.1.length = 1 := beq_iff_eq.mp one
    obtain ⟨original,eqs⟩ := List.length_eq_one_iff.mp only
    have first : row s = original := by simp [row,eqs]
    obtain ⟨unique,forwards,back⟩ : (row s).vars.Nodup ∧
        (∀ v ∈ (row s).vars,v ∈ Wires.locals q) ∧ (∀ v ∈ Wires.locals q,v ∈ (row s).vars) := by
      rw [← same]
      simpa [compares,beq_iff_eq,List.dedup_eq_self,List.all_eq_true,List.contains_iff_mem] using comp
    have parity : (Wires.input q).1.Holds a ↔ s.1.Holds a := by
      have perm := (List.perm_ext_iff_of_nodup good.2.1 unique).mpr fun v => ⟨back v,forwards v⟩
      have sums := (perm.map a).sum_eq
      have goodRhs : original.rhs = true := first ▸ odd
      simp only [Wires.input,AffineSystem.Holds,List.forall_mem_singleton,AffineEquation.Holds,eqs,goodRhs,sums,first]
    have ordinary : (Wires.input q).2.eval a = s.2.eval a := by
      rw [← same]
      change (outsideRows s.2 (row s).vars ++ (source s).2.map Wires.link).eval a = _
      rw [← beq_iff_eq.mp forms]
      exact partition_eval s.2 (row s).vars a
    simp only [Model,parity,ordinary]
  · contradiction

theorem recognize_input {q : Wires.Source} (good : Wires.Ready q) : recognize (Wires.input q) = some q := by
  let ns := Wires.locals q
  let links := q.2.map Wires.link
  have baseRows {r : Clause Nat} (used : r ∈ q.1) : touches ns r = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨l,seen,inner⟩ := (touches_iff ns r).mp yes
    exact (good.2.2.2 l.1 inner).1 (CNF.mem_vars.mpr ⟨r,used,l.2,seen⟩)
  have insideRows {r : Clause Nat} (used : r ∈ links) : touches ns r = true := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
    exact (touches_iff ns _).mpr ⟨(e.1,false),List.mem_cons_self,List.mem_map_of_mem he⟩
  have outer : outsideRows (q.1 ++ links) ns = q.1 := by
    unfold outsideRows
    rw [List.filter_append]
    have unchanged : (q.1.filter fun r => !touches ns r) = q.1 :=
      List.filter_eq_self.mpr (fun r used => by rw [baseRows used]; rfl)
    have dropped : (links.filter fun r => !touches ns r) = [] :=
      (List.filter_congr fun r used => by rw [insideRows used]).trans (by simp)
    rw [unchanged,dropped,List.append_nil]
  have inner : localRows (q.1 ++ links) ns = links := by
    unfold localRows
    rw [List.filter_append]
    have dropped : q.1.filter (touches ns) = [] :=
      (List.filter_congr fun _ used => baseRows used).trans (by simp)
    have unchanged : links.filter (touches ns) = links := List.filter_eq_self.mpr fun _ used => insideRows used
    rw [dropped,unchanged,List.nil_append]
  have normalized : rows (Wires.input q) = links := by
    change (localRows (q.1 ++ links) ns).map orient = links
    rw [inner]
    simp [links,List.map_map,Function.comp_def,orient,Wires.link]
  have read : source (Wires.input q) = q := by
    have left : (source (Wires.input q)).1 = q.1 := outer
    have right : (source (Wires.input q)).2 = q.2 := by
      change (rows (Wires.input q)).map endpoints = q.2
      rw [normalized]
      change (q.2.map Wires.link).map endpoints = q.2
      simp [List.map_map,Function.comp_def,endpoints,Wires.link]
    exact Prod.ext left right
  have covered : compares (Wires.locals q,Wires.locals q) = true := by
    simp [compares,List.dedup_eq_self.mpr good.2.1,List.all_eq_true]
  have rowInput : row (Wires.input q) = ⟨Wires.locals q,true⟩ := rfl
  have count : (Wires.input q).1.length = 1 := rfl
  dsimp only [recognize]
  rw [read,normalized,rowInput,count]
  simp [covered,links]

def run (s : State) : Option Bool := (recognize s).bind Wires.solve

theorem run_input {q : Wires.Source} (good : Wires.Ready q) : run (Wires.input q) = Wires.solve q := by
  simp only [run,recognize_input good,Option.bind_some]

def solve (k rank : Nat) (s : State) : Option Bool := (run s).orElse fun _ => OneSignal.solve k rank s

def solveSignals (k rank : Nat) (f : Formula) : Option Bool := solve k rank (compile f)

theorem run_exact {s : State} {b : Bool} (found : run s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨q,selected,answer⟩ := Option.bind_eq_some_iff.mp found
  have good := ((Wires.solve_iff q).mp (by simp [answer])).1
  exact (Wires.solve_exact answer).trans (exists_congr (recognize_exact selected good))

theorem solve_exact {k rank : Nat} {s : State} {b : Bool} (found : solve k rank s = some b) : b = true ↔ Satisfiable s := by
  cases known : run s with
  | none => exact OneSignal.solve_exact (by simpa only [solve,known,Option.orElse_none] using found)
  | some prior =>
    have eq : prior = b := Option.some.inj (by simpa only [solve,known,Option.orElse_some] using found)
    subst b
    exact run_exact known

theorem solveSignals_exact {k rank : Nat} {f : Formula} {b : Bool} (found : solveSignals k rank f = some b) :
    b = true ↔ ∃ a,f.eval (value a) = true :=
  (solve_exact found).trans (compile_exact f)

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.WireEntry
