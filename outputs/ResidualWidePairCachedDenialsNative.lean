import ResidualWidePairCachedDenials
import ResidualWidePairCapacityNative
import ResidualProjectedPinsSharedOracleNative

namespace CanonicalResidual.WidePairSupport.CachedDenials

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (candidates denial)

set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev N := encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev O := GuardImplicationTable.encOracle
private abbrev E := encPair C O
private abbrev OB := encOption B

theorem key_poly : ComputableInPolyTime key R R := by
  let first := headD (encA := L) (encL := R) (0,false)
  let second := first.comp (listTail L)
  let same := beq first.fst' second.fst'
  let increasing := binary_lt' first.fst' second.fst'
  let singleton := cons' first (const [])
  let forward := cons' first (cons' second (const []))
  let backward := cons' second (cons' first (const []))
  let pair := same.ite singleton (increasing.ite forward backward)
  let isTwo := beq (length_list L) (const (encOut := encUnary) 2)
  refine (isTwo.ite pair id').of_enc_eq ?_
  intro q
  rcases q with _ | ⟨l,_ | ⟨r,_ | ⟨s,rest⟩⟩⟩
  · rfl
  · rfl
  · simp [key,beq_iff_eq]
  · rfl

private theorem check_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Clause Nat =>
    ProjectedPins.Shared.check p.1 p.2) (encPair O R) B := by
  let Y := encPair O R
  let X := encPair Y L
  let fields := fst X L
  let pairs := fields.fst'.fst'.prod (fields.snd'.prod (snd X L))
  let inner := allWithInput
    (test := fun (p : (GuardImplicationTable.Oracle × Clause Nat) × Literal Nat) b =>
      ProjectedPins.Shared.compatible p.1.1 p.2 b)
    (fst Y L).snd' (ProjectedPins.Shared.compatible_poly.comp pairs)
  let outer := allWithInput
    (test := fun (p : GuardImplicationTable.Oracle × Clause Nat) a =>
      p.2.all (ProjectedPins.Shared.compatible p.1 a)) (snd O R) inner
  exact bool_and' (bool_not.comp (fst O R).fst') outer

theorem viable_poly : ComputableInPolyTime (fun p : GuardImplicationTable.Oracle × Clause Nat =>
    viable p.1 p.2) (encPair O R) B := by
  have switch : ComputableInPolyTime denial R R := map ((fst N B).prod (bool_not.comp (snd N B)))
  exact check_poly.comp ((fst O R).prod (switch.comp (snd O R)))

private theorem candidates_poly : ComputableInPolyTime candidates C C :=
  (ConsequenceClosure.shortWords_poly L 2).comp GuardImplicationTable.vertices_poly

theorem keys_poly : ComputableInPolyTime keys C C :=
  (AutarkyProfile.dedup_poly R).comp ((map key_poly).comp candidates_poly)

private theorem frame_poly : ComputableInPolyTime (fun f : CNF Nat => GuardImplicationTable.build
    (ImplicationCover.base f)) C O :=
  GuardImplicationTable.build_poly.comp (filter (unary_le' (length_list L) (const 2)))

attribute [local irreducible] WidePairSupport.learns viable

theorem answer_poly : ComputableInPolyTime (fun p : (CNF Nat × GuardImplicationTable.Oracle) × Clause Nat =>
    answer p.1.1 p.1.2 p.2) (encPair E R) B := by
  let args := fst E R
  let q := snd E R
  have ready : ComputableInPolyTime (fun p : (CNF Nat × GuardImplicationTable.Oracle) × Clause Nat =>
      viable p.1.2 p.2) (encPair E R) B := viable_poly.comp (args.snd'.prod q)
  have test : ComputableInPolyTime (fun p : (CNF Nat × GuardImplicationTable.Oracle) × Clause Nat =>
      WidePairSupport.learns p.1.1 p.2) (encPair E R) B :=
    WidePairSupport.learns_poly.comp (args.fst'.prod q)
  unfold answer
  exact ite' ready test (const (encIn := encPair E R) (encOut := B) true)

theorem hits_poly : ComputableInPolyTime hits C C := by
  have withFrame : ComputableInPolyTime (fun p : CNF Nat × GuardImplicationTable.Oracle =>
      (keys p.1).filter (answer p.1 p.2)) E C :=
    filterWithInput (test := fun (p : CNF Nat × GuardImplicationTable.Oracle) q => answer p.1 p.2 q)
      (keys_poly.comp (fst C O)) answer_poly
  have packed : ComputableInPolyTime (fun f : CNF Nat => (f,GuardImplicationTable.build
      (ImplicationCover.base f))) C E := id'.prod frame_poly
  exact (withFrame.comp packed).of_enc_eq (fun _ => rfl)

theorem learned_poly : ComputableInPolyTime learned C C := by
  let test := contains (fst (encPair C C) R).snd' (key_poly.comp (snd (encPair C C) R))
  have withHits := filterWithInput
    (test := fun (p : CNF Nat × CNF Nat) q => p.2.contains (key q))
    (candidates_poly.comp (fst C C)) test
  exact withHits.comp (id'.prod hits_poly)

theorem enrich_poly : ComputableInPolyTime enrich C C := listAppend' id' learned_poly

theorem afterInspect_poly (k cap : Nat) : ComputableInPolyTime (afterInspect k cap) C OB := by
  let prior := TwoWideBinaryClosure.Cached.decideCNF_poly k cap
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (prior.comp enrich_poly) prior ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  let first := TwoWideBinaryClosure.Cached.decideCNF k cap (enrich f)
  let second := TwoWideBinaryClosure.Cached.decideCNF k cap f
  change OB (first.orElse fun _ => second) = OB (first.elim second some)
  cases first <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    Capacity.inspect_poly (afterInspect_poly k cap) ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  cases Capacity.inspect f <;> rfl

end CanonicalResidual.WidePairSupport.CachedDenials
