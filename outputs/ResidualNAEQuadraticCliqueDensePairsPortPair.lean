import ResidualNAEQuadraticCliqueDensePairsPortProfiles
import ResidualNAEQuadraticCliqueDensePairsPortScore

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs

open Recover
open Iteration (evalInteger)

set_option maxHeartbeats 1650000
attribute [local irreducible] pad

theorem PortObstruction.pair_search_refuses {e : Energy} (shape : PortObstruction e.2) (clauses : Nat) :
    PairBoundary.search clauses e.2 = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro p _
  let pieces := PairBoundary.pieces p e.2
  obtain ⟨main,_,_,others⟩ := shape.port_piece_carries (pairPorts p) (by change 2 ≤ 5; decide)
  have internal (xs : List Coupling) (seen : xs ∈ pieces) (yes : PairBoundary.touchesInterior p xs = true) :
      xs = main := by
    by_contra off
    obtain ⟨r,here,test⟩ := List.any_eq_true.mp yes
    have portSeen : xs ∈ PortPartition.pieces (pairPorts p) e.2 := by
      rw [← pair_pieces_ports]
      exact seen
    have inPorts := others xs portSeen off r here
    have falseAt (v : Nat) (inside : v ∈ pairPorts p) : PairBoundary.internal p v = false := by
      apply Bool.eq_false_of_not_eq_true
      intro good
      have h := (PairBoundary.internal_spec p v).mp good
      simp only [pairPorts,List.mem_cons,List.not_mem_nil,or_false] at inside
      exact inside.elim h.1 h.2
    rw [falseAt _ inPorts.1,falseAt _ inPorts.2] at test
    cases test
  have uniq : pieces.Nodup := by
    change (PairBoundary.pieces p e.2).Nodup
    rw [pair_pieces_ports]
    exact PortPartition.pieces_nodup _ _
  have small : (pieces.filter (PairBoundary.touchesInterior p)).length ≤ [main].length :=
    (uniq.sublist List.filter_sublist).length_le_of_subset (fun xs h =>
      List.mem_singleton.mpr (internal xs (List.mem_filter.mp h).1 (List.mem_filter.mp h).2))
  have no : ¬ 1 < (pieces.filter (PairBoundary.touchesInterior p)).length := by simpa using small
  unfold PairBoundary.attempt PairBoundary.properSplit
  change (if decide (1 < (pieces.filter (PairBoundary.touchesInterior p)).length) then _ else none) = none
  simp [no]

private theorem pair_agreement {p : Key} {a b : Nat → Bool} (h : PairBoundary.relative p a = PairBoundary.relative p b) :
    ∀ v ∈ pairPorts p, (a v ^^ a p.1) = (b v ^^ b p.1) := by
  intro v hv
  simp only [pairPorts,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl
  · simp
  · simpa [PairBoundary.relative,Bool.xor_comm] using h

private theorem sum_patch_scores (rs : List Energy) (a : Nat → Bool) :
    (rs.map (fun q => PairBoundary.Summary.score q a)).sum =
      (rs.map Prod.fst).sum + evalInteger (rs.flatMap Prod.snd) a := by
  simp only [PairBoundary.Summary.score,List.sum_map_add,evalInteger,Articulation.sum_flat]

theorem PortObstruction.pair_raw_score {e : Energy} (shape : PortObstruction e.2) (clauses : Nat) {p : Key} (apart : p.1 ≠ p.2) (a : Nat → Bool) :
    evalInteger (PairBoundary.Summary.rawRewrite clauses p e).2 a -
      (PairBoundary.Summary.rawRewrite clauses p e).1 = evalInteger e.2 a - e.1 := by
  let es := e.2
  let rs := PairBoundary.Summary.patches clauses p es
  have canonical : Fixed.Canonical es := shape.canonical
  obtain ⟨main,seen,covers,others⟩ := shape.port_piece_carries (pairPorts p) (by change 2 ≤ 5; decide)
  have canon := port_piece_canonical canonical seen
  have onMain (s : Bool) := shape.pair_cost_refuses canon covers clauses s
  have law (ys : List Coupling) (used : ys ∈ PairBoundary.pieces p es) :
      PairBoundary.Summary.score (PairBoundary.Summary.patch clauses p ys) a = evalInteger ys a := by
    by_cases same : ys = main
    · subst ys
      simp [PairBoundary.Summary.patch,PairBoundary.Summary.score,onMain]
    · have portSeen : ys ∈ PortPartition.pieces (pairPorts p) es := by
        rw [← pair_pieces_ports]
        exact used
      have justPorts := others ys portSeen same
      obtain ⟨b,agree,value⟩ := (PairBoundary.Summary.patch_values apart clauses ys a).2
      exact value.symm.trans (eval_of_port_agreement p.1 justPorts (pair_agreement agree))
  have counted : ((PairBoundary.pieces p es).map
      (fun ys => PairBoundary.Summary.score (PairBoundary.Summary.patch clauses p ys) a)).sum =
      evalInteger es a := by
    rw [List.map_congr_left law]
    exact PairBoundary.eval_pieces p es a
  have expand :
      ((PairBoundary.pieces p es).map (fun ys => PairBoundary.Summary.score
        (PairBoundary.Summary.patch clauses p ys) a)).sum =
      (rs.map Prod.fst).sum + evalInteger (rs.flatMap Prod.snd) a := by
    have mapped : ((PairBoundary.pieces p es).map (fun ys => PairBoundary.Summary.score
        (PairBoundary.Summary.patch clauses p ys) a)).sum =
        (rs.map (fun q => PairBoundary.Summary.score q a)).sum := by
      simp only [rs,PairBoundary.Summary.patches,List.map_map,Function.comp_def]
    exact mapped.trans (sum_patch_scores rs a)
  rw [expand] at counted
  change evalInteger (rs.flatMap Prod.snd) a - (e.1 - (rs.map Prod.fst).sum) =
    evalInteger es a - e.1
  omega

theorem PortObstruction.pair_rewrite_refuses {e : Energy} (shape : PortObstruction e.2) (clauses : Nat) {p : Key} (apart : p.1 ≠ p.2) :
    PairBoundary.Summary.rewriteAt clauses e p = none := by
  have canon : Fixed.Canonical e.2 := shape.canonical
  have stable := rows_of_scaled_score (source := e)
    (ordinary := PairBoundary.Summary.rawRewrite clauses p e)
    canon (d := 1) (by decide) (fun a => by simpa only [one_mul] using shape.pair_raw_score clauses apart a)
  exact ite_eq_right (not_lt.mpr stable)

theorem PortObstruction.pair_next_refuses {e : Energy} (shape : PortObstruction e.2) (clauses : Nat) :
    PairBoundary.Summary.next clauses e = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro p hp
  exact shape.pair_rewrite_refuses clauses ((PairBoundary.candidate_spec.mp hp).2.2.ne)

theorem pair_search_refuses (e : Energy) (clauses : Nat) :
    PairBoundary.search clauses (pad e).2 = none :=
  (pad_port_obstruction e).pair_search_refuses clauses

theorem pair_raw_score (e : Energy) (clauses : Nat) {p : Key} (apart : p.1 ≠ p.2) (a : Nat → Bool) :
    evalInteger (PairBoundary.Summary.rawRewrite clauses p (pad e)).2 a -
      (PairBoundary.Summary.rawRewrite clauses p (pad e)).1 = evalInteger (pad e).2 a - (pad e).1 :=
  (pad_port_obstruction e).pair_raw_score clauses apart a

theorem pair_rewrite_refuses (e : Energy) (clauses : Nat) {p : Key} (apart : p.1 ≠ p.2) :
    PairBoundary.Summary.rewriteAt clauses (pad e) p = none :=
  (pad_port_obstruction e).pair_rewrite_refuses clauses apart

theorem pair_next_refuses (e : Energy) (clauses : Nat) :
    PairBoundary.Summary.next clauses (pad e) = none :=
  (pad_port_obstruction e).pair_next_refuses clauses

#print axioms PortObstruction.pair_search_refuses
#print axioms PortObstruction.pair_next_refuses
#print axioms pair_search_refuses
#print axioms pair_raw_score
#print axioms pair_next_refuses

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs
