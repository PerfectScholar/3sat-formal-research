import ResidualScopePairLiftCertificate
import ResidualScopePairLiftNative
import ResidualScopeConsistencyExamples

namespace CanonicalResidual.ScopePairLift

open Cslib.Logic.PL
open Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock ProjectionWidth.ChoiceBipartite.SideProjection
open SameScopeTrim (Table)
open ScopeConsistency (Tables parityRows parityRows_exact)

private def fanoTables := ScopeConsistency.tables NAE.fano

private def fanoTable (i : Nat) : Table := fanoTables[i]?.getD ([],[])

private theorem fano_scope_count : fanoTables.length = 7 := by decide +kernel

private theorem fanoTable_hit (i : Nat) (within : i < 7) : fanoTables[i]? = some (fanoTable i) := by
  unfold fanoTable
  have live : i < fanoTables.length := by rw [fano_scope_count]; exact within
  rw [List.getElem?_eq_getElem live,Option.getD_some]

private def fanoSparse : Tables := [fuse (fanoTable 0) (fanoTable 1),fuse (fanoTable 0) (fanoTable 2),
  fuse (fanoTable 0) (fanoTable 3),fuse (fanoTable 4) (fanoTable 5),fuse (fanoTable 4) (fanoTable 6)]

private theorem fano_sparse_contained : fanoSparse ⊆ lift fanoTables := by
  intro t seen
  simp only [fanoSparse,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl <;>
    exact join_occurs (fanoTable_hit _ (by decide)) (fanoTable_hit _ (by decide)) (by decide)

set_option maxRecDepth 25000 in
set_option maxHeartbeats 8000000 in
theorem fano_sparse_refutes : ScopeConsistency.emptyTable ((pass^[5]) fanoSparse) = true := by
  decide +kernel

theorem fano_refuted : run NAE.fano = some false := by
  have width : NAE.SharedSelectors.widthCheck NAE.fano = true := by decide +kernel
  have dead : reject (ScopeConsistency.tables NAE.fano) = true :=
    sparse_rejects fano_sparse_contained fano_sparse_refutes
  simp only [run,attempt,width,dead,Bool.and_self,ite_true,Option.orElse_some]

private theorem fano_horn_declines : Orientation.decideHorn NAE.fano = none := by
  have impossible : ¬ Orientation.Renamable NAE.fano := by
    rintro ⟨a,orient⟩
    have model := (CNF.eval_eq_true_iff ..).mp ((Orientation.checks_exact ..).mpr orient)
    have differ (x y : Nat) (positive : [(x,true),(y,true)] ∈ Orientation.checks NAE.fano)
        (negative : [(x,false),(y,false)] ∈ Orientation.checks NAE.fano) : a x ≠ a y := by
      intro eq
      have p := model _ positive
      have q := model _ negative
      cases h : a x <;> have hy := eq.symm.trans h <;>
        simp [Clause.eval_cons,Literal.eval,h,hy] at p q
    have h12 := differ 1 2 (by decide +kernel) (by decide +kernel)
    have h13 := differ 1 3 (by decide +kernel) (by decide +kernel)
    have h23 := differ 2 3 (by decide +kernel) (by decide +kernel)
    cases a1 : a 1 <;> cases a2 : a 2 <;> cases a3 : a 3 <;> simp [a1,a2,a3] at h12 h13 h23
  have no : TwoSAT.solve (Orientation.checks NAE.fano) = false :=
    Bool.eq_false_iff.mpr (fun yes => impossible ((Orientation.solve_checks _).mp yes))
  simp only [Orientation.decideHorn,no,Bool.false_eq_true,ite_false]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem fano_preceding_declines : ScopeConsistency.run NAE.fano = none := by
  have shape : NAE.SharedSelectors.widthCheck NAE.fano = true := by decide +kernel
  have cached : SameScopeTrim.cachedLowered NAE.fano = NAE.fano := by decide +kernel
  have binary : PairReadback.terminal NAE.fano = none := by
    apply PairReadback.terminal_wide_declines <;> decide +kernel
  have trim : SameScopeTrim.run NAE.fano = none := by
    simp only [SameScopeTrim.run,shape,ite_true,cached,SameScopeTrim.endStage,binary,
      Option.orElse_none,fano_horn_declines]
  have edges : ScopeInterface.edges NAE.fano = [] := by decide +kernel
  have iter (n : Nat) (done : Bool) : ((HornPair.nextWith ScopeInterface.edges)^[n] (NAE.fano,done)).1 = NAE.fano := by
    induction n generalizing done with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,HornPair.nextWith_of_empty edges done]
      exact ih true
  have unchanged : ScopeInterface.saturate NAE.fano = NAE.fano := iter _ false
  simp only [ScopeConsistency.run,ScopeConsistency.fano_declines.1,Option.orElse_none,
    ScopeInterface.solve,ScopeInterface.run,ScopeInterface.merged,trim,edges,List.isEmpty_nil,ite_true,unchanged]

def fanoWithoutLast : CNF Nat :=
  (NAE.fanoTriples.take 6).flatMap fun vs => [vs.map (·,true),vs.map (·,false)]

theorem fano_without_last_satisfiable : fanoWithoutLast.Satisfiable :=
  ⟨fun i => ([3,5,6] : List Nat).contains i,by decide +kernel⟩

theorem fano_without_last_not_refuted : attempt fanoWithoutLast = none := by
  cases out : attempt fanoWithoutLast with
  | none => rfl
  | some ans =>
    have value := (attempt_exact out).mpr fano_without_last_satisfiable
    subst ans
    simp [attempt] at out

def bipartite (charge : Bool) : CNF Nat :=
  parityRows 0 1 2 charge ++ parityRows 3 4 5 false ++ parityRows 6 7 8 false ++
  parityRows 0 3 6 false ++ parityRows 1 4 7 false ++ parityRows 2 5 8 false

private theorem parity_value (a : Nat → Bool) (x y z : Nat) (charge : Bool) :
    (parityRows x y z charge).eval a = true ↔ a z = ((a x ^^ a y) ^^ charge) := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;> cases charge <;>
    simp [parityRows_exact,hx,hy,hz]

theorem bipartite_unsat : ¬ (bipartite true).Satisfiable := by
  rintro ⟨a,model⟩
  simp only [bipartite,CNF.eval_append,Bool.and_eq_true,parity_value,Bool.xor_false] at model
  obtain ⟨⟨⟨⟨⟨first,second⟩,third⟩,fourth⟩,fifth⟩,sixth⟩ := model
  rw [first,second] at sixth
  rw [fourth,fifth] at third
  have bad := third.symm.trans sixth
  cases ha : a 0 <;> cases hb : a 1 <;> cases hc : a 3 <;> cases hd : a 4 <;>
    simp [ha,hb,hc,hd] at bad

theorem bipartite_sat : (bipartite false).Satisfiable := ⟨fun _ => false,by decide +kernel⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 10000000 in
theorem bipartite_fixed (charge : Bool) :
    pass (lift (ScopeConsistency.tables (bipartite charge))) = lift (ScopeConsistency.tables (bipartite charge)) := by
  cases charge <;> decide +kernel

set_option maxRecDepth 16000 in
theorem bipartite_declines (charge : Bool) : attempt (bipartite charge) = none := by
  have none : ScopeConsistency.emptyTable (lift (ScopeConsistency.tables (bipartite charge))) = false := by
    cases charge <;> decide +kernel
  rw [attempt,rejects_of_pass_fixed (bipartite_fixed charge),none]
  simp

end CanonicalResidual.ScopePairLift
