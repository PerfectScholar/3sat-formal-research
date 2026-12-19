import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationComponentBinaryCoverage
import ResidualAffineFrameConsequences

/-! Read short consequences of the binary frame once, and offer only scope-local facts to each component. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextComponent

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 550000
attribute [local irreducible] AffineWidthTwo.replace

def frameFacts (base : CNF Nat) : XORSAT.System :=
  AffineFrameConsequences.hull (base.filter AffineBinaryAbsorption.binary)

def onBlock (facts : XORSAT.System) (b : Names) : XORSAT.System :=
  facts.filter (fun e => e.vars.all b.contains)

theorem on_block_iff {f : XORSAT.System} {b : Names} {e : AffineEquation Nat} :
    e ∈ onBlock f b ↔ e ∈ f ∧ e.vars ⊆ b := by
  simp only [onBlock,List.mem_filter,List.all_eq_true,List.contains_iff_mem]
  rfl

theorem local_fact_exact {base : CNF Nat} {b : Names} {e : AffineEquation Nat}
    (thin : ProjectedPins.Binary base) :
    e ∈ onBlock (frameFacts base) b ↔
      e.vars.length ≤ 2 ∧ e.vars ⊆ base.vars ∧ e.vars ⊆ b ∧
        ∀ a, base.eval a = true → e.Holds a := by
  have same : base.filter AffineBinaryAbsorption.binary = base :=
    List.filter_eq_self.mpr fun row used => decide_eq_true (thin row used)
  rw [frameFacts,same,on_block_iff,AffineFrameConsequences.hull_iff thin]
  tauto

theorem frame_facts_hold {base : CNF Nat} {a : Nat → Bool} (sat : base.eval a = true) :
    (frameFacts base).Holds a := by
  apply AffineFrameConsequences.hull_holds
  · exact fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2
  · exact (CNF.eval_eq_true_iff _ _).mpr fun r hr =>
      (CNF.eval_eq_true_iff _ _).mp sat r (List.mem_filter.mp hr).1

def translate (source facts : XORSAT.System) : Mixed :=
  (AffineWidthTwo.replace (source ++ facts)).elim (source,[]) fun g =>
    ([],AffineWidthTwo.asCNF g)

theorem translate_exact {source facts : XORSAT.System} {a : Nat → Bool} (known : facts.Holds a) :
    (translate source facts).1.Holds a ∧ (translate source facts).2.eval a = true ↔ source.Holds a := by
  unfold translate
  cases found : AffineWidthTwo.replace (source ++ facts) with
  | none => simp only [Option.elim_none,CNF.eval_nil,and_true]
  | some g =>
    obtain ⟨same,equiv⟩ := (AffineWidthTwo.replace_spec _ _).mp found
    have narrow : AffineWidthTwo.Narrow g := same ▸ AffineWidthTwo.consequences_narrow _
    simp only [Option.elim_some,AffineSystem.Holds,List.not_mem_nil,false_implies,implies_true,
      true_and,AffineWidthTwo.asCNF_exact narrow]
    have replace := (equiv a).symm
    rw [AffineRelativeBasis.holds_append, and_iff_left known] at replace
    exact replace

theorem translate_width (source facts : XORSAT.System) :
    ProjectedPins.Binary (translate source facts).2 := by
  unfold translate
  cases AffineWidthTwo.replace (source ++ facts) with
  | none => simp [ProjectedPins.Binary]
  | some g => exact AffineWidthTwo.asCNF_width g

theorem translate_names (source facts : XORSAT.System) :
    (translate source facts).2.vars ⊆ XORSAT.labels (source ++ facts) := by
  have same : (translate source facts).2 = (ComponentBinary.translate (source ++ facts)).2 := by
    unfold translate ComponentBinary.translate
    cases AffineWidthTwo.replace (source ++ facts) <;> rfl
  rw [same]
  exact ComponentBinary.translate_names _

theorem replace_of_partial_facts {source used facts : XORSAT.System}
    (included : used ⊆ facts) (narrow : AffineWidthTwo.Narrow facts)
    (usable : ∃ g, AffineWidthTwo.Narrow g ∧ AffineWidthTwo.Equivalent (source ++ used) g) :
    (AffineWidthTwo.replace (source ++ facts)).isSome = true := by
  obtain ⟨g,thin,models⟩ := usable
  apply (AffineWidthTwo.replace_complete _).mpr
  refine ⟨g ++ facts,fun e he => (List.mem_append.mp he).elim (thin e) (narrow e),fun a => ?_⟩
  rw [AffineRelativeBasis.holds_append,AffineRelativeBasis.holds_append,←models a,
    AffineRelativeBasis.holds_append]
  exact ⟨fun ⟨row,background⟩ => ⟨⟨row,fun e he => background e (included he)⟩,background⟩,
    fun ⟨⟨row,_⟩,background⟩ => ⟨row,background⟩⟩

theorem translate_with_local_facts {source used : XORSAT.System} {base : CNF Nat} {b : Names}
    (thin : ProjectedPins.Binary base) (narrow : AffineWidthTwo.Narrow used)
    (visible : ∀ e ∈ used, e.vars ⊆ base.vars ∧ e.vars ⊆ b)
    (follows : ∀ a, base.eval a = true → used.Holds a)
    (usable : ∃ g, AffineWidthTwo.Narrow g ∧ AffineWidthTwo.Equivalent (source ++ used) g) :
    (translate source (onBlock (frameFacts base) b)).1 = [] := by
  have included : used ⊆ onBlock (frameFacts base) b := fun e he =>
    (local_fact_exact thin).mpr ⟨narrow e he,(visible e he).1,(visible e he).2,fun a ha => follows a ha e he⟩
  have known : AffineWidthTwo.Narrow (onBlock (frameFacts base) b) := fun e he =>
    AffineFrameConsequences.hull_narrow _ e (on_block_iff.mp he).1
  obtain ⟨g,recognized⟩ := Option.isSome_iff_exists.mp (replace_of_partial_facts included known usable)
  simp only [translate,recognized,Option.elim_some]

def packets (source facts : XORSAT.System) : List Mixed :=
  (sites source).map fun b => translate (ComponentBinary.component source b) (onBlock facts b)

def assemble (s : Mixed) (facts : XORSAT.System) : Mixed :=
  let work := packets s.1 facts
  (ComponentBinary.constants s.1 ++ work.flatMap Prod.fst,s.2 ++ work.flatMap Prod.snd)

def compress (s : Mixed) : Mixed :=
  let p := LocalRank.project s []
  assemble p (frameFacts p.2)

private theorem packets_exact (source facts : XORSAT.System) (a : Nat → Bool)
    (known : facts.Holds a) :
    AffineSystem.Holds ((packets source facts).flatMap Prod.fst) a ∧
      CNF.eval a ((packets source facts).flatMap Prod.snd) = true ↔
      ∀ b ∈ sites source, (ComponentBinary.component source b).Holds a := by
  simp only [packets,AffineSystem.Holds,CNF.eval_eq_true_iff,List.forall_mem_flatMap,List.forall_mem_map]
  have localFacts (b : Names) : (onBlock facts b).Holds a := fun e he => known e (on_block_iff.mp he).1
  constructor
  · rintro ⟨eqs,rows⟩ b hb
    exact (translate_exact (localFacts b)).mp ⟨eqs b hb,(CNF.eval_eq_true_iff _ _).mpr (rows b hb)⟩
  · intro each
    exact ⟨fun b hb => ((translate_exact (localFacts b)).mpr (each b hb)).1,
      fun b hb => (CNF.eval_eq_true_iff _ _).mp ((translate_exact (localFacts b)).mpr (each b hb)).2⟩

theorem assemble_exact (s : Mixed) (a : Nat → Bool) :
    (assemble s (frameFacts s.2)).1.Holds a ∧ (assemble s (frameFacts s.2)).2.eval a = true ↔
      s.1.Holds a ∧ s.2.eval a = true := by
  simp only [assemble,AffineRelativeBasis.holds_append,CNF.eval_append,Bool.and_eq_true]
  rw [ComponentBinary.components_exact s.1 a]
  constructor
  · rintro ⟨⟨empty,eqs⟩,base,rows⟩
    exact ⟨⟨empty,(packets_exact _ _ _ (frame_facts_hold base)).mp ⟨eqs,rows⟩⟩,base⟩
  · rintro ⟨⟨empty,blocks⟩,base⟩
    obtain ⟨eqs,rows⟩ := (packets_exact _ _ _ (frame_facts_hold base)).mpr blocks
    exact ⟨⟨empty,eqs⟩,base,rows⟩

theorem compress_sat (s : Mixed) : Satisfiable (compress s) ↔ Satisfiable s :=
  (exists_congr (assemble_exact (LocalRank.project s []))).trans (BeforePhases.project_sat s [])

theorem compress_preserves_frame (s : Mixed) (a : Nat → Bool) :
    (compress s).1.Holds a ∧ (compress s).2.eval a = true ↔
      ∃ w, s.1.Holds w ∧ s.2.eval w = true ∧ ∀ v ∈ s.2.vars, w v = a v := by
  unfold compress
  rw [assemble_exact]
  change (LocalRank.project s []).1.Holds a ∧ s.2.eval a = true ↔ _
  rw [BeforePhases.project_visible]
  constructor
  · rintro ⟨⟨w,holds,same⟩,model⟩
    have agree (v : Nat) (seen : v ∈ s.2.vars) : w v = a v := same v (Or.inl seen)
    exact ⟨w,holds,(CNF.eval_congr agree).trans model,agree⟩
  · rintro ⟨w,holds,model,same⟩
    refine ⟨⟨w,holds,fun v seen => same v (seen.resolve_right List.not_mem_nil)⟩,?_⟩
    exact (CNF.eval_congr same).symm.trans model

theorem compress_binary {s : Mixed} (thin : ProjectedPins.Binary s.2) :
    ProjectedPins.Binary (compress s).2 := by
  intro r used
  change r ∈ s.2 ++ (packets (LocalRank.project s []).1 (frameFacts s.2)).flatMap Prod.snd at used
  rcases List.mem_append.mp used with existing | emitted
  · exact thin r existing
  · obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp emitted
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    exact translate_width _ _ r inside

def attemptMixed (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  Saturation.attempt rank cap held width (compress s)

theorem attempt_mixed_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : attemptMixed rank cap held width s = some b) : b = true ↔ Satisfiable s :=
  (Saturation.attempt_exact hit).trans (compress_sat s)

def attempt (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  attemptMixed rank cap held width (Raw.decode f)

theorem attempt_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : attempt rank cap held width f = some b) : b = true ↔ f.Satisfiable :=
  (attempt_mixed_exact hit).trans (Raw.decode_sat f)

def solveDecoded (rank cap held width : Nat) (s : Mixed) : Option Bool :=
  (attemptMixed rank cap held width s).orElse fun _ => ComponentBinary.solveDecoded rank cap held width s

theorem solve_decoded_exact {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : solveDecoded rank cap held width s = some b) : b = true ↔ Satisfiable s := by
  cases first : attemptMixed rank cap held width s with
  | none => exact ComponentBinary.solve_decoded_exact (by simpa only [solveDecoded,first,Option.orElse_none] using hit)
  | some found =>
    have same : found = b := by simpa only [solveDecoded,first,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ attempt_mixed_exact first

theorem solve_decoded_retains {rank cap held width : Nat} {s : Mixed} {b : Bool}
    (hit : ComponentBinary.solveDecoded rank cap held width s = some b) : solveDecoded rank cap held width s = some b := by
  cases first : attemptMixed rank cap held width s with
  | none => simp only [solveDecoded,first,Option.orElse_none,hit]
  | some found =>
    have same := Bool.eq_iff_iff.mpr ((attempt_mixed_exact first).trans (ComponentBinary.solve_decoded_exact hit).symm)
    simp only [solveDecoded,first,Option.orElse_some,same]

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (solveDecoded rank cap held width (Raw.decode f)).orElse fun _ => Saturation.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  cases first : solveDecoded rank cap held width (Raw.decode f) with
  | none => exact Saturation.solve_cnf_exact (by simpa only [solveCNF,first,Option.orElse_none] using hit)
  | some found =>
    have same : found = b := by simpa only [solveCNF,first,Option.orElse_some,Option.some.injEq] using hit
    exact same ▸ ((solve_decoded_exact first).trans (Raw.decode_sat f))

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (old : ComponentBinary.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  cases first : solveDecoded rank cap held width (Raw.decode f) with
  | none =>
    have same : ComponentBinary.solveDecoded rank cap held width (Raw.decode f) = none := by
      cases earlier : ComponentBinary.solveDecoded rank cap held width (Raw.decode f) with
      | none => rfl
      | some answer =>
        have seen := solve_decoded_retains earlier
        rw [first] at seen
        cases seen
    simpa only [solveCNF,first,Option.orElse_none,ComponentBinary.solveCNF,same] using old
  | some answer =>
    have same := Bool.eq_iff_iff.mpr (((solve_decoded_exact first).trans (Raw.decode_sat f)).trans
      (ComponentBinary.solve_cnf_exact old).symm)
    simp only [solveCNF,first,Option.orElse_some,same]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextComponent
