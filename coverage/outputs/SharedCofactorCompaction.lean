import SharedCofactorPipelineReplay

namespace CanonicalResidual.Coverage.SharedCofactorFold.Compaction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SemanticSupport
open WidthThreeProjection (subsumes subsumes_exact)
open ThreeGroupsOneException (Formula)

def redundant (base : Formula) (row : Clause Nat) : Bool :=
  base.any (fun old => subsumes (old,row))

def tailRows (p : Parts) : Formula := p.1.2 ++ [join p]

/-- Preserve the pivot-free rows and omit a generated row when an old row
already implies it. This also identifies equal literal sets in another order. -/
def compact (p : Parts) : Formula :=
  p.1.1 ++ (tailRows p).filter (fun row => !redundant p.1.1 row)

theorem compact_eval (p : Parts) (a : Nat → Bool) : (compact p).eval a = (folded p).eval a := by
  unfold compact folded tailRows
  rw [List.append_assoc, CNF.eval_append, CNF.eval_append]
  cases base : p.1.1.eval a with
  | false => simp
  | true =>
    simp only [Bool.true_and]
    apply Bool.eq_iff_iff.mpr
    rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
    constructor
    · intro retained r hr
      cases dropped : redundant p.1.1 r with
      | false => exact retained r (List.mem_filter.mpr ⟨hr, by simp [dropped]⟩)
      | true =>
        obtain ⟨old, seen, sub⟩ := List.any_eq_true.mp dropped
        obtain ⟨l, site, good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp base old seen)
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l, subsumes_exact.mp sub site, good⟩
    · intro full r kept
      exact full r (List.mem_filter.mp kept).1

private theorem subsumes_poly : ComputableInPolyTime subsumes (encPair R R) encBool :=
  allWithInput (fst R R)
    (contains (fst (encPair R R) L).snd' (snd (encPair R R) L))

private theorem redundant_poly : ComputableInPolyTime
    (fun p : Formula × Clause Nat => redundant p.1 p.2) (encPair F R) encBool :=
  anyWithInput (test := fun (p : Formula × Clause Nat) old => subsumes (old,p.2))
    (fst F R) (subsumes_poly.comp ((snd (encPair F R) R).prod (fst (encPair F R) R).snd'))

theorem compact_poly : ComputableInPolyTime compact E F := by
  let p := fst (encPair F F) (encPair R R)
  let r := snd (encPair F F) (encPair R R)
  have join_poly : ComputableInPolyTime join E R :=
    (AutarkyProfile.dedup_poly L).comp (listAppend' r.fst' r.snd')
  have tail : ComputableInPolyTime tailRows E F :=
    listAppend' p.snd' (cons' join_poly (const (encOut := F) []))
  have keep : ComputableInPolyTime
      (fun p : Formula × Formula => p.2.filter (fun row => !redundant p.1 row))
      (encPair F F) F :=
    filterWithInput (snd F F)
      (bool_not.comp (redundant_poly.comp ((fst (encPair F F) R).fst'.prod (snd (encPair F F) R))))
  exact listAppend' p.fst' (keep.comp (p.fst'.prod tail))

def run (f : Formula) : Option Formula :=
  (Search.pick f).map (fun x => compact (Search.recovered (f,x)))

theorem run_poly : ComputableInPolyTime run F (encOption F) :=
  optionMapWithInput (f := fun (f : Formula) x => compact (Search.recovered (f,x)))
    Search.pick_poly (compact_poly.comp Search.proposal_poly.snd'.snd')

theorem fixture_compacts : run SearchFixture.formula = some FourColumnDisjointExceptions.formula := by
  decide +kernel

theorem fixture_old_entry_and_core :
    ChoiceRelaxation.solve 1 (ChoiceLearning.prepareThree 1
      ((run SearchFixture.formula).getD [])) = none ∧
    DirectRecognition.normalizedSolve 0 ((run SearchFixture.formula).getD []) = some true := by
  simp [fixture_compacts, FourColumnDisjointExceptions.normalized_id,
    FourColumnDisjointExceptions.actual_368, FourColumnDisjointExceptions.four_row_core_answers]

end CanonicalResidual.Coverage.SharedCofactorFold.Compaction
