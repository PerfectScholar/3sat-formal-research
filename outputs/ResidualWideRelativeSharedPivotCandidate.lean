import ResidualWideRelativeSharedCandidate
import ResidualWideRelativePivotRestriction

namespace CanonicalResidual.WideRelativeCompletion.SharedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Entry.Exterior (Batch Report)
open AffineAbsorption (State)
open Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1400000

def pairRequests (p : Batch × Batch) : List (Request × Request) :=
  (p.1.2.zip p.2.2).map fun r => (Entry.requestOf r.1,Entry.requestOf r.2)

def finishOffers (base : CNF Nat) (offered : List (Option State)) : Option State :=
  if offered.all Option.isSome then some (Entry.merge base (offered.filterMap id)) else none

def joined (p : Option State × Option State) : Option Pair :=
  p.1.bind fun left => p.2.map fun right => (left,right)

def assemblePair (p : Batch × Batch) : Option Pair :=
  let offers := (pairRequests p).map fun q => compilePair q.1 q.2
  joined (finishOffers p.1.1 (offers.map Prod.fst),finishOffers p.2.1 (offers.map Prod.snd))

private theorem zipped_offers (a b : List Report) (equal : a.length = b.length) :
    let offers := (a.zip b).map fun r => compilePair (Entry.requestOf r.1) (Entry.requestOf r.2)
    offers.map Prod.fst = a.map Entry.compileReport ∧ offers.map Prod.snd = b.map Entry.compileReport := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at equal
    | cons y ys =>
      have rest := ih ys (Nat.succ.inj equal)
      simp only [compile_pair_exact] at rest
      simp only [List.zip_cons_cons,List.map_cons,compile_pair_exact]
      exact ⟨congrArg (Entry.compileReport x :: ·) rest.1,congrArg (Entry.compileReport y :: ·) rest.2⟩

theorem assemble_pair_exact (p : Batch × Batch) (equal : p.1.2.length = p.2.2.length) :
    assemblePair p = joined (Entry.assemble p.1,Entry.assemble p.2) := by
  unfold assemblePair
  simp only [pairRequests,List.map_map,Function.comp_def]
  have sides := zipped_offers p.1.2 p.2.2 equal
  simp only [List.map_map,Function.comp_def] at sides
  rw [sides.1,sides.2]
  rfl

theorem phase_report_count (batch : Batch) (n : Nat) (value : Bool) : (phase batch n value).2.length = batch.2.length := by
  unfold phase
  split <;> simp [Condition.restrict]

def forPivotShared (batch : Batch) (n : Nat) : Option Pair := assemblePair (phase batch n false,phase batch n true)

theorem for_pivot_shared_exact (batch : Batch) (n : Nat) : forPivotShared batch n = forPivot batch n := by
  apply assemble_pair_exact
  exact (phase_report_count batch n false).trans (phase_report_count batch n true).symm

def pickShared (batch : Batch) : Option Pair := (names batch).findSome? (forPivotShared batch)

theorem pick_shared_exact (batch : Batch) : pickShared batch = pick batch := by
  rw [pickShared,pick,funext (for_pivot_shared_exact batch)]

def sharedCandidateCount (xs : List (Request × Request)) : Nat :=
  (xs.filter fun q => samePositive q.1 q.2).length

def candidateBuildCount (xs : List (Request × Request)) : Nat :=
  (xs.map fun q => if samePositive q.1 q.2 then 1 else 2).sum

theorem candidate_build_count (xs : List (Request × Request)) :
    candidateBuildCount xs + sharedCandidateCount xs = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    cases h : samePositive q.1 q.2 <;>
      simp [candidateBuildCount,sharedCandidateCount,h] at ih ⊢ <;> omega

private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev Ms := encList M
private abbrev Rep := encPair (encList N) (encPair (encList R) (encList R))
private abbrev Reps := encList Rep
private abbrev T := encPair C Reps
private abbrev I := encPair (encPair (encList N) (encList (encList B))) (encList (encList B))
private abbrev Is := encList (encPair I I)
private abbrev O := encOption M
private abbrev Os := encList O
private abbrev OP := encOption (encPair M M)

theorem pair_requests_poly : ComputableInPolyTime pairRequests (encPair T T) Is := by
  let pairs := (zip Rep Rep).comp ((fst T T).snd'.prod (snd T T).snd')
  let draw := (Entry.request_poly.comp (fst Rep Rep)).prod (Entry.request_poly.comp (snd Rep Rep))
  exact (map draw).comp pairs

theorem finish_offers_poly : ComputableInPolyTime (fun p : CNF Nat × List (Option State) => finishOffers p.1 p.2)
    (encPair C Os) O := by
  let xs := snd C Os
  let pass := allWithInput (test := fun (_ : CNF Nat × List (Option State)) s => s.isSome)
    xs ((snd (encPair C Os) O).optionIsSome)
  have keep : ComputableInPolyTime (fun rs : List (Option State) => rs.filterMap id) Os Ms :=
    (flatMapWithInput (f := fun (_ : List (Option State)) s => s.toList)
      (id' (encIn := Os)) (Entry.option_state_to_list_poly.comp (snd Os O))).of_enc_eq
      (fun _ => by rw [List.filterMap_eq_flatMap_toList]; rfl)
  let out := (optionSome M).comp (Entry.merge_polytime.comp ((fst C Os).prod (keep.comp xs)))
  exact pass.ite out (const (encOut := O) none)

theorem joined_poly : ComputableInPolyTime joined (encPair O O) OP := by
  let Q := encPair O O
  let X := encPair Q M
  let pack : ComputableInPolyTime (fun q : ((Option State × Option State) × State) × State => (q.1.2,q.2))
      (encPair X M) (encPair M M) := (fst X M).snd'.prod (snd X M)
  have upper : ComputableInPolyTime (fun q : (Option State × Option State) × State => q.1.2.map (q.2,·)) X OP := by
    exact (optionElimWithInput (body := fun (q : (Option State × Option State) × State) s => some (q.2,s))
      (fst Q M).snd' (const (encOut := OP) none) ((optionSome (encPair M M)).comp pack)).of_enc_eq
      (fun p => by cases p.1.2 <;> rfl)
  exact (optionElimWithInput (body := fun (p : Option State × Option State) s => p.2.map (s,·))
    (fst O O) (const (encOut := OP) none) upper).of_enc_eq
    (fun ⟨l,_⟩ => by cases l <;> rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem assemble_pair_poly : ComputableInPolyTime assemblePair (encPair T T) OP := by
  let H := encPair T T
  let Offered := encList (encPair O O)
  let stash := (id' (encIn := H)).prod ((map compile_pair_poly).comp pair_requests_poly)
  let src := fst H Offered
  let saved := snd H Offered
  let left := finish_offers_poly.comp (src.fst'.fst'.prod ((map (fst O O)).comp saved))
  let right := finish_offers_poly.comp (src.snd'.fst'.prod ((map (snd O O)).comp saved))
  exact joined_poly.comp ((left.prod right).comp stash)

theorem for_pivot_shared_poly : ComputableInPolyTime (fun p : Batch × Nat => forPivotShared p.1 p.2)
    (encPair T N) OP := assemble_pair_poly.comp ((phase_poly false).prod (phase_poly true))

theorem pick_shared_poly : ComputableInPolyTime pickShared T OP := findSome_poly names_poly for_pivot_shared_poly

end CanonicalResidual.WideRelativeCompletion.SharedPivot
