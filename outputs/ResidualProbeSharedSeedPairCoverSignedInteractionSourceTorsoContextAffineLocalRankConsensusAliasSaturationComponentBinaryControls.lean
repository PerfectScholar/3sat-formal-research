import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationComponentBinaryCoverage
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawPhaseBarrier
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ComponentBinary.Control

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 550000
attribute [local irreducible] AffineWidthTwo.replace translate compress layout

def localGate : AffineCertificate.Gate := (20,21,22,true)

def localPins (impossible : Bool) : CNF Nat :=
  [[(20,!impossible)],[(21,false)],[(22,false)]]

def gates : List AffineCertificate.Gate := PhaseBarrier.gates 3 ++ [localGate]

def frame (impossible : Bool) : CNF Nat := PhaseBarrier.scaffold 3 ++ localPins impossible

def formula (impossible : Bool) : CNF Nat := AffineScopedImage.reify gates (frame impossible)

def decoded (impossible : Bool) : Mixed := ((AffineScopedImage.repeated gates).dedup,frame impossible)

theorem decoded_raw (impossible : Bool) : Raw.decode (formula impossible) = decoded impossible := by
  have checked : (frame impossible).all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases impossible <;> decide +kernel
  exact Raw.decode_reify _ _ (fun r used => of_decide_eq_true (List.all_eq_true.mp checked r used))

theorem formula_width (impossible : Bool) : ∀ r ∈ formula impossible, r.length ≤ 3 := by
  have checked : (formula impossible).all (fun r => Decidable.decide (r.length ≤ 3)) = true := by
    cases impossible <;> decide +kernel
  exact fun r used => of_decide_eq_true (List.all_eq_true.mp checked r used)


private def publicNames : Names := [0,1,2]
private def oddNames : Names := [20,21,22]
private def oldSite : Names := [0,3,4,1,2]
private def oddRow : AffineEquation Nat := ⟨oddNames,true⟩
private def widePart : XORSAT.System := [oddRow]
private def equalPart : XORSAT.System := [⟨[0,1],false⟩,⟨[0,2],false⟩]

private theorem narrow_frame (impossible : Bool) : ProjectedPins.Binary (decoded impossible).2 := by
  have rows : (decoded impossible).2.all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
    cases impossible <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp rows r hr)

private theorem projected (impossible : Bool) :
    (LocalRank.project (decoded impossible) []).1 = equalPart ++ widePart := by
  cases impossible <;> decide +kernel

private theorem original_layout (impossible : Bool) :
    layout (decoded impossible) = ([oddNames,oldSite],PhaseBarrier.scaffold 3) := by
  cases impossible <;> decide +kernel

private def one (i : Nat) : Nat → Bool := ([i] : Names).contains

private theorem check_affine {f : XORSAT.System} {a : Nat → Bool}
    (checked : f.all (fun e => Decidable.decide (e.Holds a)) = true) : f.Holds a :=
  fun e he => of_decide_eq_true (List.all_eq_true.mp checked e he)

private theorem no_pair_encoding {f : XORSAT.System} (wide : oddRow ∈ f)
    (left : f.Holds (one 20)) (middle : f.Holds (one 21)) (right : f.Holds (one 22)) :
    ¬ ∃ g, AffineWidthTwo.Narrow g ∧ AffineWidthTwo.Equivalent f g := by
  rintro ⟨g,narrow,equiv⟩
  have med := AffineWidthTwo.majorityClosed_narrow narrow _ _ _
    ((equiv _).mp left) ((equiv _).mp middle) ((equiv _).mp right)
  have forced := ((equiv _).mpr med) oddRow wide
  exact (by decide +kernel : ¬ oddRow.Holds (fun i =>
    BoundaryStates.majority (one 20 i) (one 21 i) (one 22 i))) forced

private theorem no_wide_translation : AffineWidthTwo.replace widePart = none := by
  cases candidate : AffineWidthTwo.replace widePart with
  | none => rfl
  | some g =>
    have representable := (AffineWidthTwo.replace_complete widePart).mp (by simp only [candidate,Option.isSome_some])
    exact (no_pair_encoding List.mem_cons_self (check_affine (by decide +kernel))
      (check_affine (by decide +kernel)) (check_affine (by decide +kernel)) representable).elim

theorem global_declines (impossible : Bool) : BeforePhases.attempt (formula impossible) = none := by
  change AffineBinaryAbsorption.solveBinary (Raw.decode (formula impossible)) = none
  rw [decoded_raw]
  cases status : AffineBinaryAbsorption.solveBinary (decoded impossible) with
  | none => rfl
  | some answer =>
    obtain ⟨g,narrow,exactly⟩ := (BeforePhases.binary_recognizes (narrow_frame impossible)).mp
      (by simp only [status,Option.isSome_some])
    rw [projected] at exactly
    have odd : oddRow ∈ equalPart ++ widePart := List.mem_append_right _ List.mem_cons_self
    exact (no_pair_encoding odd (check_affine (by decide +kernel)) (check_affine (by decide +kernel))
      (check_affine (by decide +kernel)) ⟨g,narrow,exactly⟩).elim

private theorem independent_three :
    (ProjectedPins.projection (PhaseBarrier.scaffold 3) publicNames).length = 8 := by
  have thin : ProjectedPins.Binary (PhaseBarrier.scaffold 3) := by
    have checked : (PhaseBarrier.scaffold 3).all (fun r => Decidable.decide (r.length ≤ 2)) = true := by
      decide +kernel
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp checked r hr)
  have extend : ∀ a : Nat → Bool, ∃ w, (PhaseBarrier.scaffold 3).eval w = true ∧
      ∀ v ∈ publicNames, w v = a v := by
    intro a
    let w (i : Nat) := if i = 5 then true else a i
    refine ⟨w,?_,?_⟩
    · apply (CNF.eval_eq_true_iff _ _).mpr
      intro row used
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
      exact (Clause.eval_eq_true_iff _ _).mpr ⟨(PhaseBarrier.guard 3,true),by simp,rfl⟩
    · intro v present
      have different : v ≠ 5 := by intro eq; subst v; exact (by decide : 5 ∉ publicNames) present
      simp [w,different]
  rw [full_projection thin (by decide) extend,allStamps_count]
  rfl

theorem uncompressed_declines (impossible : Bool) (rank held width : Nat) :
    Raw.attempt rank 4 held width (formula impossible) = none := by
  rw [Raw.attempt,decoded_raw,Saturation.attempt]
  have live : XORSAT.Satisfiable (decoded impossible).1 := by
    refine ⟨one 20,check_affine ?_⟩
    cases impossible <;> decide +kernel
  have listed : oldSite ∈ (layout (decoded impossible)).1 := by rw [original_layout]; simp
  have p : boundary (PhaseBarrier.scaffold 3).distinctVars oldSite = publicNames := by decide +kernel
  have big : 4 < (ProjectedPins.projection (layout (decoded impossible)).2
      (boundary (layout (decoded impossible)).2.distinctVars oldSite)).length := by
    rw [original_layout]
    change 4 < (ProjectedPins.projection (PhaseBarrier.scaffold 3)
      (boundary (PhaseBarrier.scaffold 3).distinctVars oldSite)).length
    rw [p,independent_three]
    decide
  rw [collect_none_of_large_projection (narrow_frame impossible) live listed big,Option.bind_none]

private theorem only_wide_remains (impossible : Bool) :
    compress (decoded impossible) = (widePart,frame impossible ++ (translate equalPart).2) := by
  have groups : sites (equalPart ++ widePart) = [oddNames,publicNames] := by decide +kernel
  have oddEquation : component (equalPart ++ widePart) oddNames = widePart := by decide +kernel
  have evenEquations : component (equalPart ++ widePart) publicNames = equalPart := by decide +kernel
  have empties : constants (equalPart ++ widePart) = [] := by decide +kernel
  have untranslated : translate widePart = (widePart,([] : CNF Nat)) := by
    rw [translate,no_wide_translation,Option.elim_none]
  have translated : (translate equalPart).1 = [] := by
    apply translate_of_representable
    refine ⟨equalPart,?_,fun _ => Iff.rfl⟩
    have widths : equalPart.all (fun e => Decidable.decide (e.vars.length ≤ 2)) = true := by decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp widths e he)
  unfold compress
  have original : (LocalRank.project (decoded impossible) []).2 = frame impossible := rfl
  simp only [projected,original,packets,groups,List.map_cons,List.map_nil,oddEquation,evenEquations,untranslated,
    translated,empties,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_nil]

private theorem remaining_layout (impossible : Bool) :
    layout (compress (decoded impossible)) =
      ([oddNames],cross [oddNames] (frame impossible ++ (translate equalPart).2)) := by
  have names : sites widePart = [oddNames] := by decide +kernel
  rw [only_wide_remains,layout]
  change (sites widePart,cross (sites widePart) (frame impossible ++ (translate equalPart).2)) = _
  rw [names]

private theorem retained_count (impossible : Bool) (block : Names)
    (_there : block ∈ (layout (compress (decoded impossible))).1) :
    (piece (compress (decoded impossible)) block).1.length ≤ 1 := by
  rw [only_wide_remains]
  change (widePart.filter (touches block)).length ≤ 1
  exact List.length_filter_le ..

private theorem no_remaining_ports (impossible : Bool) (block : Names)
    (there : block ∈ (layout (compress (decoded impossible))).1) :
    boundary (layout (compress (decoded impossible))).2.distinctVars block = [] := by
  rw [remaining_layout impossible] at there ⊢
  obtain rfl := List.mem_singleton.mp there
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro name inside
  obtain ⟨inBlock,external⟩ := boundary_mem.mp inside
  have allOther : name = 20 ∨ name = 21 ∨ name = 22 := by simpa [oddNames] using inBlock
  obtain ⟨row,used,sign,hit⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp external)
  have crossRow : row ∈ cross [oddNames] (frame impossible ++ (translate equalPart).2) := used
  obtain ⟨original,notLocal⟩ := mem_cross.mp crossRow
  rcases List.mem_append.mp original with initial | added
  · rcases List.mem_append.mp initial with base | localRow
    · obtain ⟨i,idx,rfl⟩ := List.mem_map.mp base
      have small : i < 3 := List.mem_range.mp idx
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
      rcases hit with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · omega
      · have guard : PhaseBarrier.guard 3 = 5 := rfl
        rw [guard] at allOther
        omega
    · have internal : (localPins impossible).all (LocalRank.inside oddNames) = true := by
        cases impossible <;> decide +kernel
      exact notLocal ⟨oddNames,List.mem_cons_self,List.all_eq_true.mp internal row localRow⟩
  · have inSummary : name ∈ (translate equalPart).2.vars := CNF.mem_vars.mpr ⟨row,added,sign,hit⟩
    have known := translate_names equalPart inSummary
    have labelSet : XORSAT.labels equalPart = publicNames := by decide +kernel
    rw [labelSet] at known
    simp [publicNames] at known
    omega

private theorem source_sat (impossible : Bool) : (formula impossible).Satisfiable ↔ impossible = false := by
  rw [←Raw.decode_sat,decoded_raw]
  constructor
  · rintro ⟨a,affine,ordinary⟩
    have row : oddRow ∈ (decoded impossible).1 := by cases impossible <;> decide +kernel
    have all : (PhaseBarrier.scaffold 3 ++ localPins impossible).eval a = true := ordinary
    rw [CNF.eval_append,Bool.and_eq_true] at all
    have pinned := all.2
    have values : a 20 = !impossible ∧ a 21 = false ∧ a 22 = false := by
      simpa [localPins,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval] using pinned
    have needs := affine oddRow row
    simpa [oddRow,oddNames,AffineEquation.Holds,Bool.add_eq_xor,values.1,values.2.1,values.2.2] using needs
  · rintro rfl
    let witness := ([5,20] : Names).contains
    exact ⟨witness,check_affine (by decide +kernel),by decide +kernel⟩

theorem local_compression_decides (impossible : Bool) (held width : Nat) :
    ComponentBinary.attempt 1 4 held width (formula impossible) = some (!impossible) := by
  obtain ⟨b,hit⟩ := attempt_mixed_of_two_ports (rank := 1) (cap := 4) (held := held) (width := width)
    (narrow_frame impossible) (by decide) (retained_count impossible)
    (fun block there => by rw [no_remaining_ports impossible block there]; decide)
  have outcome : ComponentBinary.attempt 1 4 held width (formula impossible) = some b := by
    simpa only [ComponentBinary.attempt,decoded_raw] using hit
  have correct := (ComponentBinary.attempt_exact outcome).trans (source_sat impossible)
  have same : b = !impossible := Bool.eq_iff_iff.mpr (by simpa using correct)
  exact outcome.trans (congrArg some same)

theorem matched_control (impossible : Bool) (held width : Nat) :
    BeforePhases.attempt (formula impossible) = none ∧ Raw.attempt 1 4 held width (formula impossible) = none ∧
      ComponentBinary.attempt 1 4 held width (formula impossible) = some (!impossible) :=
  ⟨global_declines impossible,uncompressed_declines impossible 1 held width,local_compression_decides impossible held width⟩

theorem combined_verdict (impossible : Bool) (held width : Nat) :
    ComponentBinary.solveCNF 1 4 held width (formula impossible) = some (!impossible) := by
  have early : AffineBinaryAbsorption.solveBinary (Raw.decode (formula impossible)) = none :=
    global_declines impossible
  have result : attemptMixed 1 4 held width (Raw.decode (formula impossible)) = some (!impossible) :=
    local_compression_decides impossible held width
  simp only [ComponentBinary.solveCNF,ComponentBinary.solveDecoded,early,result,
    Option.orElse_none,Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ComponentBinary.Control
