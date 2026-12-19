import ResidualScopeFormulaHullTable
import ResidualScopeFormulaHullNative

/-! Decide exactness with one 2-SAT probe per surviving projected word. -/
namespace CanonicalResidual.PinSummary.ClauseHull.Formula.TableHull

open Cslib.Logic.PL Cslib.Complexity
open AffineUnionRecognition (Closed)
open SameScopeTrim (Table scope value)
open ScopeConsistency (Names Word)

def probe (p : Prepared) (ns : Names) (w : Word) : Bool :=
  TwoSAT.solve ((if value ns w p.1.2 then p.2.2 else p.2.1) ++ unitPins (pins ns w))

private theorem probe_formula (f : CNF Nat) (v : Nat) (ns : Names) (w : Word) :
    probe (prepare f v) ns w =
      TwoSAT.solve (f.restrict v (value ns w v) ++ unitPins (pins ns w)) := by
  cases h : value ns w v <;> simp [probe,prepare,h]

theorem probe_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) {v : Nat}
    (shared : common f v = true) {ns : Names} (included : v ∈ ns) (w : Word) :
    probe (prepare f v) ns w = true ↔
      ∃ a : Nat → Bool, f.eval a = true ∧ agrees ns w a := by
  have narrow : ∀ r ∈ f.restrict v (value ns w v) ++ unitPins (pins ns w), r.length ≤ 2 := by
    intro r used
    rcases List.mem_append.mp used with old | unit
    · exact restrict_two width shared _ _ old
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp unit
      simp
  rw [probe_formula,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right narrow]
  apply exists_congr
  intro a
  rw [CNF.eval_append,Bool.and_eq_true,eval_unitPins,pins_exact]
  exact and_congr_left (fun same => by rw [CNF.eval_restrict_of_eq (same v included).symm])

def scan (p : Prepared) (t : Table) : Bool := t.2.any (probe p t.1)

private theorem effective_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ effective f, r.length ≤ 3 := fun r used => width r (effective_mem.mp used).1

private theorem table_pivot {f : CNF Nat} {l : Lit} (found : CommonPivot.find (effective f) = some l) :
    l.1 ∈ (table f).1 := by
  have shared := common_iff.mp (find_common found)
  change l.1 ∈ anchor (effective f)
  generalize eq : effective f = g at *
  cases g with
  | nil => simp [CommonPivot.find] at found
  | cons r rest =>
    have intro_ := shared r List.mem_cons_self
    simpa [anchor,scope,names] using intro_

theorem scan_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    {l : Lit} (found : CommonPivot.find (effective f) = some l) :
    scan (prepare (effective f) l.1) (table f) = true ↔ ¬ Closed f := by
  rw [closed_iff_no_model_in_hull]
  simp only [not_not,scan,List.any_eq_true]
  have seen := table_pivot found
  have shared := find_common found
  constructor
  · rintro ⟨w,hw,hit⟩
    obtain ⟨a,good,same⟩ := (probe_exact (effective_width width) shared seen w).mp hit
    exact ⟨a,(effective_eval f a).symm ▸ good,(table_reads f width a).mpr ⟨w,hw,same⟩⟩
  · rintro ⟨a,yes,hull⟩
    obtain ⟨w,used,same⟩ := (table_reads f width a).mp hull
    exact ⟨w,used,(probe_exact (effective_width width) shared seen w).mpr
      ⟨a,(effective_eval f a) ▸ yes,same⟩⟩

def runEffective (g : CNF Nat) : Option Bool :=
  (CommonPivot.find g).elim (if g.isEmpty then some true else none)
    (fun l => some (!(scan (prepare g l.1) (saturate (projected g)))))

def run (f : CNF Nat) : Option Bool := runEffective (effective f)

theorem run_same (f : CNF Nat) (width : ∀ r ∈ f, r.length ≤ 3) :
    run f = Formula.run f := by
  unfold run Formula.run runEffective Formula.runEffective
  cases found : CommonPivot.find (effective f) with
  | none => rfl
  | some l =>
    have fast := scan_exact width found
    have slower := Formula.scan_exact (effective_width width)
      (fun _ used => (effective_mem.mp used).2) (find_common found)
    have eq := Bool.eq_iff_iff.mpr (fast.trans ((not_congr (effective_closed f)).symm.trans slower.symm))
    change some (!(scan (prepare (effective f) l.1) (table f))) =
      some (!(Formula.scan (prepare (effective f) l.1)))
    rw [eq]

theorem run_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) {b : Bool}
    (returned : run f = some b) : b = true ↔ Readable f :=
  Formula.run_exact width ((run_same f width).symm.trans returned)

theorem run_none_iff_unsat {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (returned : run f = none) : Readable f ↔ ¬ f.Satisfiable :=
  Formula.run_none_iff_unsat ((run_same f width).symm.trans returned)

def decideKnownSat (f : CNF Nat) : Bool := (run f).getD false

theorem decideKnownSat_exact {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (sat : f.Satisfiable) : decideKnownSat f = true ↔ Readable f := by
  change (run f).getD false = true ↔ Readable f
  rw [run_same f width]
  exact Formula.decideKnownSat_exact width sat

end CanonicalResidual.PinSummary.ClauseHull.Formula.TableHull
