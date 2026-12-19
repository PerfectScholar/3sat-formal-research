import ResidualGuardedParityDelayedSyndromePaired
import ResidualGuardedParityDelayedSyndromeConditionalNative
import ResidualAffineClauseLearningNative

/-! A fixed cluster width and two pinned variables still give a binary polynomial certificate. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Paired

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem encNames)
open SignatureImage (encBody encBlock)

private abbrev Block := Equations × Body
private abbrev encNamesPair := encPair encNat encNat
private abbrev encCandidate := encPair encNamesPair encBool
private abbrev encCandidates := encList encCandidate

set_option maxHeartbeats 500000

private def both (u v : Nat) : List Candidate := [((u,v),false),((u,v),true)]

theorem candidates_count (G : Equations) (fs : Body) :
    (candidates G fs).length = 2*(XORSAT.labels (Learning.vocabulary G fs)).length^2 := by
  let labels := XORSAT.labels (Learning.vocabulary G fs)
  have inner (ns : List Nat) (u : Nat) : (ns.flatMap (both u)).length = 2*ns.length := by
    induction ns with
    | nil => rfl
    | cons v vs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 2+2*vs.length = 2*(vs.length+1)
      omega
  have outer (ns : List Nat) : (ns.flatMap (fun u => labels.flatMap (both u))).length =
      ns.length*(2*labels.length) := by
    induction ns with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons,List.length_append,inner,ih,List.length_cons,Nat.add_mul,Nat.one_mul,
        Nat.add_comm]
  change (labels.flatMap (fun u => labels.flatMap (both u))).length = _
  rw [outer,pow_two,Nat.mul_left_comm]

attribute [local irreducible] Learning.vocabulary XORSAT.labels ComputableInPolyTime encPair encList

private theorem both_poly : ComputableInPolyTime
    (fun uv : Nat × Nat => both uv.1 uv.2) encNamesPair encCandidates := by
  have signed (b : Bool) : ComputableInPolyTime (fun uv : Nat × Nat => (uv,b))
      encNamesPair encCandidate :=
    (id' (encIn := encNamesPair)).prod (const (encIn := encNamesPair) (encOut := encBool) b)
  have empty : ComputableInPolyTime (fun _ : Nat × Nat => ([] : List Candidate))
      encNamesPair encCandidates := const []
  exact cons' (encA := encCandidate) (signed false) (cons' (encA := encCandidate) (signed true) empty)

private theorem candidateLine_poly : ComputableInPolyTime
    (fun p : List Nat × Nat => p.1.flatMap (both p.2))
    (encPair encNames encNat) encCandidates := by
  let outer := encPair encNames encNat
  have pair : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => (p.1.2,p.2))
      (encPair outer encNat) encNamesPair :=
    ((fst outer encNat).snd').prod (snd outer encNat)
  exact flatMapWithInput (encB := encCandidate)
    (f := fun (p : List Nat × Nat) v => both p.2 v) (fst encNames encNat) (both_poly.comp pair)

private theorem candidateList_poly : ComputableInPolyTime
    (fun names : List Nat => names.flatMap fun u => names.flatMap (both u))
    encNames encCandidates :=
  flatMapWithInput (encB := encCandidate)
    (f := fun (names : List Nat) u => names.flatMap (both u)) (id' (encIn := encNames)) candidateLine_poly

private theorem candidates_poly : ComputableInPolyTime
    (fun p : Block => candidates p.1 p.2) encBlock encCandidates := by
  have labels : ComputableInPolyTime (fun p : Block => XORSAT.labels (Learning.vocabulary p.1 p.2))
      encBlock encNames := AffineRows.labels_poly.comp Learning.vocabulary_poly
  exact (candidateList_poly.comp labels).of_enc_eq (fun _ => rfl)

private theorem equation_poly : ComputableInPolyTime equation encCandidate encEqn := by
  have make : ComputableInPolyTime (fun p : List Nat × Bool => AffineEquation.mk p.1 p.2)
      (encPair encNames encBool) encEqn := by fun_prop
  let names := fst encNamesPair encBool
  exact make.comp ((cons' names.fst' (cons' names.snd' (const []))).prod (snd encNamesPair encBool))

private theorem learns_poly (k : Nat) :
    ComputableInPolyTime (fun p : Block × Candidate => learns k p.1.1 p.1.2 p.2)
      (encPair encBlock encCandidate) encBool := by
  let block := fst encBlock encCandidate
  let c := snd encBlock encCandidate
  let left := c.fst'.fst'
  let right := c.fst'.snd'
  let sign := c.snd'
  let pin := AffineClauseLearning.pin_poly
  let assumeFalse := pin.comp (left.prod (const false))
  let assumeTrue := pin.comp (left.prod (const true))
  let same := pin.comp (right.prod sign)
  let different := pin.comp (right.prod (bool_not.comp sign))
  let impossible := Conditional.denies_poly k
  let base := block.fst'
  let body := block.snd'
  have low := impossible.comp (((cons' different base).prod body).prod assumeFalse)
  have high := impossible.comp (((cons' same base).prod body).prod assumeTrue)
  exact bool_and' low high

attribute [local irreducible] learns candidates equation

theorem guard_poly (k : Nat) :
    ComputableInPolyTime (fun p : Block => guard k p.1 p.2) encBlock encSystem := by
  have retained := filterWithInput (test := fun p c => learns k p.1 p.2 c) candidates_poly (learns_poly k)
  unfold guard
  exact listAppend' (fst encSystem encBody) ((map equation_poly).comp retained)

theorem probe_poly (k : Nat) :
    ComputableInPolyTime (fun p : Block => probe k p.1 p.2) encBlock (encOption encBool) :=
  Target.probe_poly.comp ((guard_poly k).prod (snd encSystem encBody))

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Paired

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Paired.probe_poly
