import ResidualCNFParityEliminationFundamentalCycles
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankCoverage
import ResidualAffineLocalRankSharedScaffold

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Satisfiable)

namespace Local
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (layout piece attempt_of_two_ports)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold
  (attempt attempt_poly attempt_eq)
end Local

set_option maxHeartbeats 3250000
set_option maxRecDepth 9300
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev O := encOption B
private abbrev C := encCNF
private abbrev S := encParityCNF
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := XORSAT.encoding

private theorem key_poly : ComputableInPolyTime key E N := by
  let raw := binary_pair' (fst N N) (snd N N)
  exact binary_add' (binary_mul' (const 2) raw) (const 1)

private theorem difference_poly : ComputableInPolyTime difference E encEqn := by
  have names := cons' (fst N N) (cons' (snd N N) (const []))
  exact encAffineEquation_mk_polyTime N names (const true)

private theorem depends_poly :
    ComputableInPolyTime (fun p : (List Edge × Edge) × Edge => depends p.1.1 p.1.2 p.2)
      (encPair (encPair Es E) E) B := by
  let args := fst (encPair Es E) E
  let tail := snd (encPair Es E) E
  have positive := difference_poly.comp args.snd'
  have units := testedRows_poly.comp (args.fst'.prod tail)
  exact XORSAT.computableInPolyTime_solve.comp (cons' positive units)

private theorem path_poly : ComputableInPolyTime
    (fun p : List Edge × Edge => path p.1 p.2) (encPair Es E) Es :=
  filterWithInput (test := fun (p : List Edge × Edge) t => depends p.1 p.2 t)
    (fst Es E) depends_poly

private theorem row_poly :
    ComputableInPolyTime (fun p : List Edge × Edge => row p.1 p.2) (encPair Es E) encEqn := by
  let root := key_poly.comp (snd Es E)
  let labels := (map key_poly).comp path_poly
  exact encAffineEquation_mk_polyTime N (cons' root labels) (const false)

private theorem chords_poly :
    ComputableInPolyTime (fun p : List Edge × List Edge => chords p.1 p.2) (encPair Es Es) Es := by
  let query := encPair Es Es
  let inTree := contains (fst query E).snd' (snd query E)
  exact filterWithInput (test := fun (p : List Edge × List Edge) e => !p.2.contains e)
    (fst Es Es) (bool_not.comp inTree)

theorem build_poly : ComputableInPolyTime build Es G := by
  let tree := greedyTree_poly
  let offered := chords_poly.comp (id'.prod tree)
  let form := row_poly.comp ((tree.comp (fst Es E)).prod (snd Es E))
  exact mapWithInput (f := fun edges e => row (greedyTree edges) e) offered form

def prepare (f : ParityCNF) : State := (build (supportEdges f),labelFrame f)

theorem prepare_equiv (f : ParityCNF) : Satisfiable (prepare f) ↔ Satisfiable (Cycles.prepare f) := by
  apply exists_congr
  intro a
  exact and_congr_left' (build_cycle_equiv (supportEdges_nodup f) a)

theorem prepare_poly : ComputableInPolyTime prepare S (encPair G C) :=
  (build_poly.comp supportEdges_poly).prod labelFrame_poly

def localRun (k : Nat) (f : ParityCNF) : Option Bool := Local.attempt k 4 (prepare f)

theorem local_exact {k : Nat} {f : ParityCNF} {b : Bool}
    (shape : Shape f) (found : localRun k f = some b) : b = true ↔ ∃ a, parityEval f a = true := by
  change Local.attempt k 4 (prepare f) = some b at found
  rw [Local.attempt_eq] at found
  exact (CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.attempt_exact found).trans
    ((prepare_equiv f).trans (prepare_sat shape))

theorem local_of_two_ports {k : Nat} {f : ParityCNF} (shape : Shape f)
    (rank : ∀ block ∈ (Local.layout (prepare f)).1, (Local.piece (prepare f) block).1.length ≤ k)
    (boundary : ∀ block ∈ (Local.layout (prepare f)).1,
      (Local.boundary (Local.layout (prepare f)).2.distinctVars block).length ≤ 2) :
    (localRun k f).isSome = true := by
  obtain ⟨b,found⟩ := Local.attempt_of_two_ports (frame_width shape) (by decide : 4 ≤ 4) rank boundary
  simp [localRun,Local.attempt_eq,found]

theorem local_poly (k : Nat) : ComputableInPolyTime (localRun k) S O :=
  (Local.attempt_poly k 4).comp prepare_poly

def run (k : Nat) (f : ParityCNF) : Option Bool :=
  if shapeCheck f then (localRun k f).orElse (fun _ => Separators.run k f) else none

theorem run_exact {k : Nat} {f : ParityCNF} {b : Bool} (found : run k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  unfold run at found
  split at found
  · rename_i checked
    cases selected : localRun k f with
    | none => exact Separators.run_exact (by simpa [selected] using found)
    | some x =>
      have eq : x = b := by simpa [selected] using found
      subst b
      exact local_exact ((shapeCheck_exact f).mp checked) selected
  · cases found

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) S O :=
  shapeCheck_poly.ite
    (CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (local_poly k) (Separators.run_poly k))
    (const none)


def runRaw (k : Nat) (f : CNF Nat) : Option Bool := (compileVisible f).bind (run k)

theorem runRaw_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : runRaw k f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,parsed,decided⟩ := Option.bind_eq_some_iff.mp hit
  rw [run_exact decided]
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨model,sat,_⟩ := (compileVisible_exact f parsed a).mp fit
    exact ⟨model,sat⟩
  · rintro ⟨a,sat⟩
    exact ⟨a,(compileVisible_exact f parsed a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

theorem runRaw_poly (k : Nat) : ComputableInPolyTime (runRaw k) C O := by
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) g => run k g)
    compileVisible_poly (const none) ((run_poly k).comp (snd C S))
  exact machine.of_enc_eq (fun f => by unfold runRaw; cases compileVisible f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental
