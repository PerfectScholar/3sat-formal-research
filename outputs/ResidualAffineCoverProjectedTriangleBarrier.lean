import ResidualAffineCoverProjectedTrianglePins

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineCoverTwoCuts (scan scan_correct directions probe independent stage after cell ask
  probe_unshared join_false independent_exact fallback)
open AffineCoverGuard.Restriction (rank findUnion findUnion_exact)
open AffineRelativeBasis (select_length)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)

set_option maxRecDepth 15500
set_option maxHeartbeats 1800000

private theorem mixed_stops {g : CNF Nat} (thin : SparseMixed g) :
    AffineCoverGrouped.Saturation.close ([],g.map deny) = ([],g.map deny) := by
  let q : Query := ([],g.map deny)
  have wide (d : Equations) (used : d ∈ q.2) : 3 ≤ rank q.1 d := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    have spec := thin.1 r hr
    change 3 ≤ rank [] (deny r)
    rw [denial_rank spec.2]
    rcases spec.1 with one | two <;> omega
  have lives (d : Equations) (used : d ∈ q.2) : XORSAT.Satisfiable (d ++ q.1) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    simpa only [q,List.append_nil] using denial_consistent (distinct_pin_names (thin.1 r hr).2)
  have single : AffineCoverClosure.pick q = none := (AffineCoverClosure.no_pick q).mpr
    fun d hd => ⟨lives d hd,show 1 < rank q.1 d from (by decide : 1 < (3 : Nat)).trans_le (wide d hd)⟩
  have pair : AffineCoverPairClosure.pickPair q = none := (AffineCoverPairClosure.no_pair q).mpr (by
    intro c hc d _
    cases hit : findUnion (q.1,(c,d)) with
    | none => rfl
    | some e =>
      have exactly : rank q.1 c = 2 := (findUnion_exact hit).1.2.2.1
      have large := wide c hc
      omega)
  have noOffer : AffineCoverGrouped.Saturation.offer q = none :=
    (AffineCoverGrouped.Saturation.offer_none q).mpr (by
      intro e proper cover
      obtain ⟨a,side⟩ := proper.1
      obtain ⟨sideOn,baseOn⟩ := (AffineCoverGrouped.side_exact q.1 e a).mp side
      obtain ⟨d,hd,_,two,_,_⟩ := cover a baseOn sideOn
      have w := wide d hd
      omega)
  have idle : AffineCoverGrouped.Saturation.step q = q := by
    simp [AffineCoverGrouped.Saturation.step,AffineCoverGrouped.Saturation.ordinary,single,pair,noOffer]
  exact Function.iterate_fixed idle q.2.length

private theorem sparse_cells {g : CNF Nat} (thin : SparseMixed g) (e f : Eqn)
    (live : XORSAT.Satisfiable (cell ([],g.map deny) e f).1) :
    ask (cell ([],g.map deny) e f) ≠ some false := by
  exact sparse_rank_two_open thin (show rank [] [f,e] ≤ 2 from select_length _ _) live

theorem sparse_no_learns {g : CNF Nat} (thin : SparseMixed g) : learn ([],g.map deny) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d used
  obtain ⟨e,_,f,_,check,_⟩ := learned_exact.mp used
  exact sparse_cells thin e f check.1 check.2.2

theorem triangle_free_bank_empty {f : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f) :
    (finish (compile f)).2 = [] :=
  no_first_learning_stays_empty (sparse_no_learns (prepared_sparse linear quiet))

private theorem scan_no_false {g : CNF Nat} (thin : SparseMixed g) :
    scan ([],g.map deny) ≠ some false := by
  intro hit
  let q : Query := ([],g.map deny)
  obtain ⟨e,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨f,_,picked⟩ := List.exists_of_findSome?_eq_some found
  have report : probe q e f = some false := picked
  by_cases enabled : independent (stage q e) f = true
  · rw [probe_unshared _ _ _ enabled] at report
    have fails : ask (cell q e f) = some false := ((join_false ..).mp ((join_false ..).mp report).1).1
    exact sparse_cells thin e f ((independent_exact _ _ _).mp enabled).1 fails
  · simp [probe,after,enabled] at report

theorem sparse_mixed_no_refutation {g : CNF Nat} (thin : SparseMixed g) :
    Iteration.run ([],g.map deny) ≠ some false := by
  intro hit
  let q : Query := ([],g.map deny)
  change Iteration.run q = some false at hit
  have closed : AffineCoverGrouped.Saturation.close q = q := mixed_stops thin
  have frame : (finish q).1.1.1 = q :=
    congrArg (fun p : Frame => p.1.1) (rounds_shape (seed q) _ (List.nil_sublist _)).1
  have final : premise (finish q) = q := by
    unfold premise
    rw [frame,no_first_learning_stays_empty (sparse_no_learns thin),List.append_nil]
  have finishNo : AffineCoverPairClosure.finish q ≠ some false := by
    intro no
    have yes : XORSAT.solve q.1 = true := by
      change XORSAT.solve [] = true
      decide +kernel
    unfold AffineCoverPairClosure.finish at no
    split at no
    · simp [yes] at no
    · contradiction
  have noFallback : fallback q ≠ some false := by
    intro no
    cases verdict : AffineCoverPairClosure.finish q with
    | some bit => exact finishNo (verdict.trans (by simpa [fallback,verdict] using no))
    | none => exact scan_no_false thin (by simpa [fallback,verdict] using no)
  rw [Iteration.run,closed,runFrom] at hit
  cases old : fallback q with
  | some bit => exact noFallback (old.trans (by simpa [old] using hit))
  | none =>
    have no : AffineCoverPairClosure.finish q = some false := by
      simpa only [old,final,AffineCoverGrouped.Saturation.run,closed] using hit
    exact finishNo no

theorem triangle_free_no_refutation {f : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f) :
    ProjectedSource.runCNF f ≠ some false :=
  sparse_mixed_no_refutation (prepared_sparse linear quiet)

theorem triangle_free_unsat_abstains {f : CNF Nat} (linear : HornPair.LinearThree f) (quiet : NoTriangle f)
    (unsat : ¬ f.Satisfiable) : ProjectedSource.runCNF f = none := by
  cases reply : ProjectedSource.runCNF f with
  | none => rfl
  | some bit =>
    cases bit with
    | false => exact (triangle_free_no_refutation linear quiet reply).elim
    | true => exact (unsat ((ProjectedSource.runCNF_exact reply).mp rfl)).elim

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier

