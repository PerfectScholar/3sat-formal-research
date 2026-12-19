
import ConflictFanoutGap
import BicliqueAutoControls

namespace CanonicalResidual.Coverage.ConflictFanout.Witness

open Cslib.Logic.PL Cslib.Complexity SemanticSupport
open ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit
open ChoiceMatching (Choice decideMatch_exact)

def q : Input := labeled (compiled (named K33.graph))

theorem raw_input : input K33.formula = q := by
  simp only [input,q,K33.literal_graph]

theorem normalized_input : input (ChoiceLearning.prepareThree 1 K33.formula) = q := by
  rw [K33.normalized_id,raw_input]

theorem rows : q.1.1.length = 87 := by
  change (labeled (compiled (named K33.graph))).1.1.length = 87
  rw [HallForest.countRows,generated_rows]
  simp [named,K33.counts.1,K33.counts.2]

private def picks : List Choice :=
  [ticket 0, ticket 1, ticket 2, ticket 3, ticket 4, ticket 5, code (.inl 0), code (.inl 12),
   code (.inl 33), code (.inl 35), code (.inl 20), ticket 6, code (.inl 37), code (.inl 30), code (.inl 38), code (.inl 1),
   code (.inl 13), code (.inl 39), code (.inl 41), code (.inl 21), ticket 7, code (.inl 43), code (.inl 31), code (.inl 44),
   code (.inl 4), code (.inl 14), code (.inl 45), code (.inl 47), code (.inl 22), ticket 8, code (.inl 49), code (.inl 32),
   code (.inl 50), code (.inl 2), code (.inl 34), code (.inl 52), code (.inl 51), code (.inl 36), code (.inl 53), code (.inl 55),
   code (.inl 56), ticket 9, code (.inl 3), code (.inl 40), code (.inl 58), code (.inl 57), code (.inl 42), code (.inl 59),
   code (.inl 61), code (.inl 62), ticket 10, code (.inl 5), code (.inl 46), code (.inl 64), code (.inl 63), code (.inl 48),
   code (.inl 65), code (.inl 67), code (.inl 68), ticket 11, code (.inl 6), code (.inl 70), ticket 12, code (.inl 69),
   code (.inl 54), code (.inl 72), code (.inl 71), code (.inl 74), code (.inl 73), code (.inl 7), code (.inl 76), ticket 13,
   code (.inl 75), code (.inl 60), code (.inl 78), code (.inl 77), code (.inl 80), code (.inl 79), code (.inl 8), code (.inl 82),
   ticket 14, code (.inl 81), code (.inl 66), code (.inl 84), code (.inl 83), code (.inl 86), code (.inl 85)]

private theorem picks_distinct : picks.Nodup := by decide +kernel
private theorem picks_size : picks.length = 87 := rfl
private theorem padded_size : (padded q 15).length = 87 := by simp [padded,rows]

private theorem checked : (picks.zip (padded q 15)).all (fun p => p.2.contains p.1) = true := by
  decide +native

/-- A literal matching certificate of 72 real colors and 15 distinct credits.
The proof checks membership and injectivity and does not run the search. -/
theorem cap15 : within q 15 = true := by
  unfold within
  apply (decideMatch_exact _).mpr
  have eq : (padded q 15).length = picks.length := padded_size.trans picks_size.symm
  let select (i : Fin (padded q 15).length) := picks[i.val]'(by have h := i.isLt; simpa only [eq] using h)
  refine ⟨select,?_,?_⟩
  · intro i j h
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff picks_distinct ..).mp h
  · intro i
    have good : i.val < (picks.zip (padded q 15)).length := by
      have z : (picks.zip (padded q 15)).length = 87 := by
        simp [List.length_zip,picks_size,padded_size]
      have hi := i.isLt
      have less : i.val < 87 := by simpa only [padded_size] using hi
      exact less.trans_le z.symm.le
    have atI : (select i,(padded q 15)[i.val]) ∈ picks.zip (padded q 15) := by
      have eqAt : (picks.zip (padded q 15))[i.val]'good = (select i,(padded q 15)[i.val]) := by
        rw [List.getElem_zip]
        rfl
      exact List.mem_iff_getElem.mpr ⟨i.val,good,eqAt⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp checked _ atI)

theorem threshold (cap : Nat) : within q cap = true ↔ 15 ≤ cap := by
  constructor
  · intro yes
    have h := necessary_cap_on_residual K33.formula cap (raw_input.symm ▸ yes)
    rw [K33.literal_graph,K33.counts.1,K33.counts.2] at h
    have n : K33.graph.1.flatten.length = 18 := by decide +kernel
    omega
  · intro lower
    exact (HallProbe.within_hall _ _).mpr fun s =>
      ((HallProbe.within_hall _ _).mp cap15 s).trans (by exact_mod_cast lower)

theorem answer15 : query 15 K33.formula = some true := by
  obtain ⟨b,hit⟩ := (query_returns_iff K33.formula 15).mpr
    (.inr (normalized_input.symm ▸ cap15))
  have sat : K33.formula ∈ ThreeSAT :=
    (BicliqueAuto.combined_sound BicliqueAuto.k33_combined_answer).mp rfl
  have yes := (query_sound hit).mpr sat
  simpa [yes] using hit

end CanonicalResidual.Coverage.ConflictFanout.Witness

#print axioms CanonicalResidual.Coverage.ConflictFanout.Witness.threshold
#print axioms CanonicalResidual.Coverage.ConflictFanout.Witness.answer15


