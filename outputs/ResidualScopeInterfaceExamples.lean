import ResidualScopeInterfaceNative

namespace CanonicalResidual.ScopeInterface

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open ProjectionWidth.ChoiceBipartite.SideProjection

def graph (x y z : Nat) (fn : Bool → Bool → Bool) : CNF Nat :=
  phases.map fun p => [(x,!p.1),(y,!p.2),(z,fn p.1 p.2)]

def twin (b : Bool) : CNF Nat :=
  graph 0 1 2 (· || ·) ++ graph 0 1 3 (· || ·) ++ graph 2 3 4 (· ^^ ·) ++ [[(4,b)]]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem twin_edge (b : Bool) : edges (twin b) = [(2,3,false)] := by
  cases b <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem old_twins_decline (b : Bool) : SameScopeTrim.run (twin b) = none := by
  cases b <;> decide +kernel

private def twinQuotient (b : Bool) : CNF Nat :=
  graph 0 1 2 (· || ·) ++ graph 0 1 2 (· || ·) ++
    [[(2,true),(4,false)],[(2,false),(4,false)],[(4,b)]]

set_option maxRecDepth 10000 in
theorem twin_quotient_exact (b : Bool) : merged (twin b) = twinQuotient b := by
  rw [merged,twin_edge]
  cases b <;> decide +kernel

private theorem terminal_of_binary_contradiction {q : CNF Nat}
    (no : ¬ (PairReadback.binary q).Satisfiable) : PairReadback.terminal q = some false := by
  have width : ∀ c ∈ PairReadback.binary q, c.length ≤ 2 :=
    fun _ used => of_decide_eq_true (List.mem_filter.mp used).2
  have implied (r : Clause Nat) : JointPivot.implies (PairReadback.binary q,[r]) = true :=
    (JointPivot.implies_spec _ _ width).mpr (fun a yes => (no ⟨a,yes⟩).elim)
  have nothing : PairReadback.uncheckedRows q = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r used
    have remaining := (List.mem_filter.mp used).2
    simp only [implied,Bool.not_true,Bool.false_eq_true] at remaining
  have small : narrow (PairReadback.binary q) = true :=
    List.all_eq_true.mpr (fun _ used => decide_eq_true (width _ used))
  have misses : TwoSAT.solve (PairReadback.binary q) = false :=
    Bool.eq_false_iff.mpr (fun ans => no ((TwoSAT.solve_eq_true_iff _).mp ans).2)
  simp [PairReadback.terminal,PairReadback.prune,nothing,small,misses]

set_option maxRecDepth 10000 in
theorem twins_decided (b : Bool) : run (twin b) = some (!b) := by
  simp only [run,old_twins_decline,Option.orElse]
  rw [twin_quotient_exact]
  have width : NAE.SharedSelectors.widthCheck (twinQuotient b) = true := by
    cases b <;> decide +kernel
  rw [SameScopeTrim.run,ite_eq_left width]
  cases b
  · let q := SameScopeTrim.cachedLowered (twinQuotient false)
    have sat : q.Satisfiable := ⟨fun _ => false,by decide +kernel⟩
    have horn : Orientation.Renamable q :=
      ⟨fun v => v != 4,(Orientation.checks_exact (fun v => v != 4) q).mp
        (by decide +kernel)⟩
    have done := (Orientation.decideHorn_spec q true).mpr ⟨horn,by simp [sat]⟩
    change SameScopeTrim.endStage q = some true
    cases old : PairReadback.terminal q with
    | none => simp [SameScopeTrim.endStage,old,done]
    | some ans =>
      have yes := (PairReadback.terminal_exact old).mpr sat
      simp [SameScopeTrim.endStage,old,yes]
  · let q := SameScopeTrim.cachedLowered (twinQuotient true)
    have positive : [(4,true)] ∈ PairReadback.binary q := by decide +kernel
    have negative : [(4,false)] ∈ PairReadback.binary q := by decide +kernel
    have no : ¬ (PairReadback.binary q).Satisfiable := by
      rintro ⟨a,model⟩
      have hp := (CNF.eval_eq_true_iff ..).mp model _ positive
      have hn := (CNF.eval_eq_true_iff ..).mp model _ negative
      cases h : a 4 <;> simp [Clause.eval_cons,Literal.eval,h] at hp hn
    change SameScopeTrim.endStage q = some false
    simp [SameScopeTrim.endStage,terminal_of_binary_contradiction no]

def disagree : CNF Nat := graph 0 1 2 (· || ·) ++ graph 0 1 3 (· && ·)

set_option maxRecDepth 10000 in
theorem similar_outputs_not_merged : edges disagree = [] := by decide +kernel

def vetoFormula : CNF Nat :=
  phases.zipIdx.map fun (p,i) => [(0,!p.1),(1,!p.2),(i+2,true)]

def vetoes : List Port := (reports vetoFormula).filter (fun p => decide (p.1.1 = (0,1)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem four_supports_needed :
    vetoes.length = 4 ∧ common vetoes (fun _ => false) = [] ∧
    ∀ ps ∈ vetoes.sublists, ps.length ≤ 3 → (common ps (fun _ => false)).isEmpty = false := by
  decide +kernel

end CanonicalResidual.ScopeInterface
