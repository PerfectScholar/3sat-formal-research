import ResidualAffineBinaryPacketsAssembly
import ResidualAffineBinaryPacketsNative
import ResidualBinaryTorsoPathCycleNative
import ResidualAffineBinaryPacketSmallSupport

namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin
open PhaseJoin.AffineRows (Equations encEqn labels_poly)
open PhaseJoin.AffineClauseVolume (Satisfiable)
open AffineAbsorption (State)
open TwoTerminal (localRows_poly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions_poly)

private abbrev G := XORSAT.encoding
private abbrev C := encCNF
private abbrev M := encPair G C
private abbrev E := encEqn
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev V := encList N
private abbrev PP := encPair N N
private abbrev J := encOption M
private abbrev Js := encList J
private abbrev Ms := encList M
private abbrev O := encOption encBool

set_option maxHeartbeats 1500000

private theorem offset_poly : ComputableInPolyTime offset M N :=
  binary_add' (BinaryTorsoPath.Cycle.fresh_poly.comp (snd G C)) (binary_sum.comp (labels_poly.comp (fst G C)))

private theorem ports_poly : ComputableInPolyTime (fun p : State × Support => ports p.1 p.2)
    (encPair M V) PP := by
  let root := (headD (encA := N) (encL := V) 0).comp (snd M V)
  let first := binary_add' (offset_poly.comp (fst M V)) (binary_mul' (const 2) root)
  exact (first.prod (binary_add' first (const 1))).of_enc_eq (fun _ => rfl)

theorem offer_poly : ComputableInPolyTime (fun p : State × Support => offer p.1 p.2)
    (encPair M V) J := by
  let X := encPair M V
  let src := fst M V
  let arg := src.fst'.prod (snd M V)
  let shared := (id' (encIn := X)).prod (BoardProjection.projected_poly.comp arg)
  let q := fst X G
  let base := snd X G
  let local_ := base.prod (localRows_poly.comp (q.fst'.snd'.prod q.snd'))
  let basis := interface_for_poly.comp ((arg.comp q).prod base)
  exact (summarize_poly.comp (((local_.prod (ports_poly.comp q)).prod basis).comp shared)).of_enc_eq
    (fun _ => rfl)

theorem reports_poly : ComputableInPolyTime reports M Js :=
  mapWithInput (f := offer) (regions_poly.comp (snd G C)) offer_poly

private theorem assemble_poly : ComputableInPolyTime (fun p : Equations × List (Option State) =>
    assemble p.1 p.2) (encPair G Js) M := by
  let select := (present_poly M).comp (snd G Js)
  have aff : ComputableInPolyTime (fun xs : List State => xs.flatMap Prod.fst) Ms G :=
    flatMapWithInput (f := fun (_ : List State) s => s.1) id' (snd Ms M).fst'
  have ordinary : ComputableInPolyTime (fun xs : List State => xs.flatMap Prod.snd) Ms C :=
    flatMapWithInput (f := fun (_ : List State) s => s.2) id' (snd Ms M).snd'
  exact (listAppend' (fst G Js) (aff.comp select)).prod (ordinary.comp select)

private theorem finish_poly : ComputableInPolyTime (fun p : Equations × List (Option State) =>
    finish p.1 p.2) (encPair G Js) J := by
  let ready := allWithInput (test := fun (_ : Equations × List (Option State)) p => p.isSome)
    (snd G Js) (optionIsSome (snd (encPair G Js) J))
  exact (ready.ite ((optionSome M).comp assemble_poly) (const (encOut := J) none)).of_enc_eq (fun _ => rfl)

theorem compile_poly : ComputableInPolyTime compile M J := by
  let empty := contains (snd G C) (const (encOut := R) [])
  exact (empty.ite (const (encOut := J) (some ([impossible],[])))
    (finish_poly.comp ((fst G C).prod reports_poly))).of_enc_eq (fun _ => rfl)

private def narrowBasis (g : Equations) : Equations :=
  AffineRelativeBasis.select [] (AffineWidthTwo.consequences g)

private theorem narrow_basis_width (g : Equations) : AffineWidthTwo.Narrow (narrowBasis g) :=
  fun e used => AffineWidthTwo.consequences_narrow g e
    (List.mem_reverse.mp ((AffineRelativeBasis.select_sublist [] (AffineWidthTwo.consequences g)).subset used))

private theorem narrow_basis_exact (g : Equations) (a : Nat → Bool) :
    (narrowBasis g).Holds a ↔ (AffineWidthTwo.consequences g).Holds a :=
  AffineRelativeBasis.select_exact [] (AffineWidthTwo.consequences g) a (by simp [AffineSystem.Holds])

/-- Move an independent basis of the narrow consequences to the binary formula. -/
def separate (s : State) : State :=
  let narrow := narrowBasis s.1
  (AffineRelativeBasis.select narrow s.1,s.2 ++ AffineWidthTwo.asCNF narrow)

theorem separate_exact (s : State) : Satisfiable (separate s) ↔ Satisfiable s := by
  let narrow := narrowBasis s.1
  apply exists_congr
  intro a
  change (AffineRelativeBasis.select narrow s.1).Holds a ∧ (s.2 ++ AffineWidthTwo.asCNF narrow).eval a = true ↔ _
  rw [CNF.eval_append,Bool.and_eq_true,AffineWidthTwo.asCNF_exact (narrow_basis_width _) a]
  constructor
  · rintro ⟨chosen,ordinary,known⟩
    exact ⟨(AffineRelativeBasis.select_exact _ _ a known).mp chosen,ordinary⟩
  · rintro ⟨old,ordinary⟩
    have known := (narrow_basis_exact s.1 a).mpr (AffineWidthTwo.consequences_sound old)
    exact ⟨(AffineRelativeBasis.select_exact _ _ a known).mpr old,ordinary,known⟩

theorem separate_poly : ComputableInPolyTime separate M M := by
  have inputs : ComputableInPolyTime (fun g : Equations => (([] : Equations),AffineWidthTwo.consequences g))
      G (encPair G G) :=
    (const (encIn := G) (encOut := G) []).prod AffineWidthTwo.consequences_poly
  have narrow : ComputableInPolyTime narrowBasis G G :=
    (AffineRelativeBasis.select_poly.comp inputs).of_enc_eq (fun _ => rfl)
  let build := (id' (encIn := M)).prod (narrow.comp (fst G C))
  let src := fst M G
  let known := snd M G
  let aff := AffineRelativeBasis.select_poly.comp (known.prod src.fst')
  let cnf := listAppend' src.snd' (Cofactor.AffineHorn.asCNF_poly.comp known)
  exact ((aff.prod cnf).comp build).of_enc_eq (fun _ => rfl)

def solvePreparedPackets (k : Nat) (s : State) : Option Bool :=
  (solveSmall 6 s).orElse fun _ => AffineRelativeBasis.solveBudget k s

private theorem solve_prepared_exact {s : State} {k : Nat} {b : Bool}
    (hit : solvePreparedPackets k s = some b) : b = true ↔ Satisfiable s := by
  cases fast : solveSmall 6 s with
  | none => exact AffineRelativeBasis.solveBudget_exact (by simpa [solvePreparedPackets,fast] using hit)
  | some v =>
    have same : v = b := by simpa [solvePreparedPackets,fast] using hit
    subst b
    exact solve_small_exact fast

def solveCompressed (k : Nat) (s : State) : Option Bool :=
  solvePreparedPackets k (separate (AffineRelativeBasis.project s))

theorem solve_compressed_exact {s : State} {k : Nat} {b : Bool} (hit : solveCompressed k s = some b) :
    b = true ↔ Satisfiable s :=
  (solve_prepared_exact hit).trans ((separate_exact _).trans (AffineRelativeBasis.project_sat s))

theorem solve_compressed_poly (k : Nat) : ComputableInPolyTime (solveCompressed k) M O := by
  have project : ComputableInPolyTime AffineRelativeBasis.project M M := BatchRepair.expose_poly
  have solver : ComputableInPolyTime (solvePreparedPackets k) M O :=
    BinaryTorsoPath.Mixed.orElse_poly (solve_small_poly 6) (AffineRelativeBasis.solveBudget_poly k)
  exact solver.comp (separate_poly.comp project)

def attempt (s : State) : Option Bool := (compile (BatchRepair.expose s)).bind (solveCompressed 2)

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨p,compiled,decided⟩ := Option.bind_eq_some_iff.mp hit
  exact (solve_compressed_exact decided).trans ((compile_exact compiled).trans (BatchRepair.expose_sat s))

theorem attempt_poly : ComputableInPolyTime attempt M O := by
  exact (optionElimWithInput (body := fun (_ : State) p => solveCompressed 2 p)
    (compile_poly.comp BatchRepair.expose_poly) (const (encOut := O) none)
    ((solve_compressed_poly 2).comp (snd M M))).of_enc_eq
    (fun s => by cases h : compile (BatchRepair.expose s) <;> simp [attempt,Function.comp_apply,h])

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets
