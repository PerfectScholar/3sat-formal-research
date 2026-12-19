import ResidualTernaryAffineHomogeneousHullNative
import ResidualTernaryAffineHomogeneousHullProjection

/-! Conjoin summaries on the original variables, before any global branching. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (encSystem)
open Turing.MultiTapeTM ComputableInPolyTime

def namesFor (q : Context) : Names := XORSAT.labels q.1 ++ q.2.distinctVars

def strengthen (q : Context) : Equations :=
  let ns := namesFor q
  ((pairs q.2).flatMap fun p => pairSummary ns (q.1,p)) ++ q.1

theorem strengthen_preserves {q : Context} {a : Assignment} (base : q.1.Holds a) (source : q.2.eval a = true) :
    (strengthen q).Holds a := by
  apply (holds_append _ _ _).mpr
  refine ⟨fun e used => ?_,base⟩
  obtain ⟨⟨r,s⟩,inPairs,uses⟩ := List.mem_flatMap.mp used
  obtain ⟨hr,hs⟩ := pairs_mem.mp inPairs
  exact pairSummary_preserves (namesFor q) (q.1,(r,s)) base
    ((CNF.eval_eq_true_iff ..).mp source r hr) ((CNF.eval_eq_true_iff ..).mp source s hs) e uses

theorem strengthen_contains {q : Context} {a : Assignment} (model : (strengthen q).Holds a)
    {r s : Clause Nat} (hr : r ∈ q.2) (hs : s ∈ q.2) :
    (pairSummary (namesFor q) (q.1,(r,s))).Holds a := by
  intro e seen
  exact model e (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(r,s),pairs_mem.mpr ⟨hr,hs⟩,seen⟩))

def rejects (q : Context) : Bool := !XORSAT.solve (strengthen q)

theorem rejects_sound {q : Context} (hit : rejects q = true) :
    ¬ ∃ a : Assignment, q.1.Holds a ∧ q.2.eval a = true := by
  rintro ⟨a,base,source⟩
  have sat := (XORSAT.solve_eq_true_iff _).mpr ⟨a,strengthen_preserves base source⟩
  simp [rejects,sat] at hit

private abbrev N := encList encNat
private abbrev C := BatchBinary.encRow
private abbrev F := encCNF
private abbrev E := encSystem
private abbrev P := encPair C C
private abbrev Q := encPair E F

set_option maxHeartbeats 700000 in
theorem pairSummary_poly :
    ComputableInPolyTime (fun p : Names × PairQuery => pairSummary p.1 p.2) (encPair N (encPair E P)) E :=
  exportEven_poly.comp' (encMid := E) compilePair_poly

private theorem namesFor_poly : ComputableInPolyTime namesFor Q N :=
  listAppend' (PhaseJoin.AffineRows.labels_poly.comp (fst E F))
    ((CNF.computableInPolyTime_distinctVars encNat).comp (snd E F))

set_option maxHeartbeats 750000 in
theorem strengthen_poly : ComputableInPolyTime strengthen Q E := by
  let base := fst E F
  let data := fst Q P
  let pair := data.fst'.prod (snd Q P)
  let summary := pairSummary_poly.comp ((namesFor_poly.comp data).prod pair)
  let all := flatMapWithInput (f := fun (q : Context) p => pairSummary (namesFor q) (q.1,p))
    (pairs_poly.comp (snd E F)) summary
  exact listAppend' all base

theorem rejects_poly : ComputableInPolyTime rejects Q encBool :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp strengthen_poly)

namespace JointFixture

def frame : Equations := [⟨[1,2,5],false⟩,⟨[3,4,5],false⟩]

def a : Clause Nat := [(1,true),(2,true)]
def b : Clause Nat := [(1,false),(2,false)]
def c : Clause Nat := [(3,false),(4,true)]
def d : Clause Nat := [(3,true),(4,false)]

def rows : Form := [a,b,c,d]
def input : Context := (frame,rows)

theorem all_pair_tests_pass : covered rows frame = false ∧ merged rows frame = false := by
  decide +kernel

private theorem upper :
    ask (compilePair [5] (frame,(a,b))) ⟨[5],true⟩ = true := by decide +kernel

private theorem lower :
    ask (compilePair [5] (frame,(c,d))) ⟨[5],false⟩ = true := by decide +kernel

theorem combined_refutes : rejects input = true := by
  unfold rejects
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro sat
  obtain ⟨x,model⟩ := (XORSAT.solve_eq_true_iff _).mp sat
  have used : [5] ⊆ namesFor input := by
    intro v hv
    simp only [List.mem_singleton] at hv
    subst v
    decide +kernel
  have a_in : a ∈ rows := by simp [rows]
  have b_in : b ∈ rows := by simp [rows]
  have c_in : c ∈ rows := by simp [rows]
  have d_in : d ∈ rows := by simp [rows]
  have on := ((pairSummary_complete (namesFor input) (frame,(a,b)) ⟨[5],true⟩ used).mpr
      ((pair_pack_exact [5] (frame,(a,b)) ⟨[5],true⟩ (List.Subset.refl _)).mp upper)) x
        (strengthen_contains model a_in b_in)
  have off := ((pairSummary_complete (namesFor input) (frame,(c,d)) ⟨[5],false⟩ used).mpr
      ((pair_pack_exact [5] (frame,(c,d)) ⟨[5],false⟩ (List.Subset.refl _)).mp lower)) x
        (strengthen_contains model c_in d_in)
  have p : x 5 = true := (PhaseJoin.AffineClauseLearning.pin_exact (5,true) x).mp on |>
    (Literal.eval_eq_true_iff x (5,true)).mp
  have n : x 5 = false := (PhaseJoin.AffineClauseLearning.pin_exact (5,false) x).mp off |>
    (Literal.eval_eq_true_iff x (5,false)).mp
  exact Bool.noConfusion (n.symm.trans p)

theorem separates :
    covered rows frame = false ∧ merged rows frame = false ∧ rejects input = true :=
  ⟨all_pair_tests_pass.1,all_pair_tests_pass.2,combined_refutes⟩

end JointFixture

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull
