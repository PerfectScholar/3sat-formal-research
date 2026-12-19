import ResidualCNFPinHallProjection
import ResidualSharedXORBinaryPairFeedbackNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix

/-! Native bit cost uses dense unary vertices and binary color payloads. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (Vertex encVertex encInstance)
open ConflictTransversal.ClassRelaxation (Color Input encInput)
open BoundaryStates (Fits)

local notation "PairSolver" => CanonicalResidual.PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs.run

set_option maxHeartbeats 1700000

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev U := encUnary
private abbrev V := encVertex
private abbrev Vs := encList V
private abbrev Ns := encList N
private abbrev Ids := encList U
private abbrev E := encPair V V
private abbrev Label := encPair V (encSum N V)
private abbrev A := encPair C Ns
private abbrev Q := encPair C R
private abbrev O := encOption B

theorem vertex_poly : ComputableInPolyTime (fun p : List Nat × Nat => vertex p.1 p.2) (encPair Ns N) V := by
  let P := encPair Ns N
  have index := findIdxWithInput (pred := fun (p : List Nat × Nat) v => v == p.2)
    (fst Ns N) (beq (snd P N) (fst P N).snd')
  exact (const (encOut := U) 0).prod index

private theorem rowEncoding_poly : ComputableInPolyTime rowEncoding (encPair Ns R) Vs := by
  let P := encPair Ns R
  have code := vertex_poly.comp ((fst P L).fst'.prod (snd P L).fst')
  exact mapWithInput (f := fun (p : List Nat × Clause Nat) (l : Literal Nat) => vertex p.1 l.1)
    (snd Ns R) code

private theorem rowsEncoding_poly : ComputableInPolyTime rowsEncoding (encPair Ns C) (encList Vs) := by
  let P := encPair Ns C
  exact mapWithInput (f := fun (p : List Nat × CNF Nat) r => rowEncoding (p.1,r)) (snd Ns C)
    (rowEncoding_poly.comp ((fst P R).fst'.prod (snd P R)))

private theorem labelEncoding_poly : ComputableInPolyTime labelEncoding (encPair Ns Ns) (encList Label) := by
  let P := encPair Ns Ns
  let inputs := fst P N
  let name := snd P N
  have free := filterWithInput (test := fun (p : List Nat × List Nat) v => !p.2.contains v)
    (fst Ns Ns) (bool_not.comp (contains inputs.snd' name))
  let u := vertex_poly.comp (inputs.fst'.prod name)
  let color := (sumInl N V).comp name
  exact mapWithInput (f := fun (p : List Nat × List Nat) v => (vertex p.1 v,Sum.inl v)) free (u.prod color)

theorem encode_poly : ComputableInPolyTime encode A encInput := by
  let f := fst C Ns
  let all := (CNF.computableInPolyTime_distinctVars N).comp f
  let rows := rowsEncoding_poly.comp (all.prod f)
  let labels := labelEncoding_poly.comp (all.prod (snd C Ns))
  exact (rows.prod (const (encOut := encList E) [])).prod labels

theorem indices_poly : ComputableInPolyTime indices A Ids :=
  ChoiceCapacity.Transversal.Deficit.HallProbe.fullCore_poly.comp encode_poly

theorem retain_poly : ComputableInPolyTime retain (encPair C Ids) C := by
  let P := encPair C Ids
  let J := encPair R U
  let source := (zipIdx R).comp (fst C Ids)
  let membership := contains (fst P J).snd' (snd P J).snd'
  have keep := filterWithInput (test := fun (p : CNF Nat × List Nat) q => p.2.contains q.2)
    source membership
  exact (map (fst R U)).comp keep

theorem trim_poly : ComputableInPolyTime trim A C :=
  retain_poly.comp ((fst C Ns).prod indices_poly)

private theorem pinRows_poly : ComputableInPolyTime pinRows R C := map (cons' id' (const []))

theorem pinned_poly : ComputableInPolyTime pinned Q C := by
  let pins := snd C R
  let names := (map (fst N B)).comp pins
  exact listAppend' (trim_poly.comp ((fst C R).prod names)) (pinRows_poly.comp pins)

def decideSmall (f : CNF Nat) : Option Bool :=
  if f.isEmpty then some true else PairSolver f

theorem decideSmall_exact {f : CNF Nat} {b : Bool} (found : decideSmall f = some b) :
    b = true ↔ f.Satisfiable := by
  cases f with
  | nil =>
    have eq : b = true := by simpa [decideSmall] using found.symm
    exact ⟨fun _ => ⟨fun _ => false,rfl⟩,fun _ => eq⟩
  | cons r rs =>
    exact PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs.run_exact (by simpa [decideSmall] using found)

theorem decideSmall_poly : ComputableInPolyTime decideSmall C O :=
  (listIsEmpty' R).ite (const (some true)) PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs.run_poly

def runPinned (p : Pinned) : Option Bool :=
  match decideSmall (pinned p) with
  | some b => some b
  | none => PairSolver (p.1 ++ pinRows p.2)

theorem runPinned_exact {p : Pinned} {b : Bool} (hit : runPinned p = some b) :
    b = true ↔ ∃ a : Nat → Bool, p.1.eval a = true ∧ Fits a p.2 := by
  cases small : decideSmall (pinned p) with
  | some verdict =>
    have decision : decideSmall (pinned p) = some b := by simpa [runPinned,small] using hit
    exact (decideSmall_exact decision).trans (pinned_exact p)
  | none =>
    have old : PairSolver (p.1 ++ pinRows p.2) = some b := by simpa [runPinned,small] using hit
    refine (PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs.run_exact old).trans (exists_congr fun a => ?_)
    simp only [CNF.eval_append,Bool.and_eq_true,pinRows_exact]

theorem runPinned_poly : ComputableInPolyTime runPinned Q O := by
  let local' := decideSmall_poly.comp pinned_poly
  let old := PhaseJoin.SharedXORFactors.BinaryFeedback.Pairs.run_poly.comp
    (listAppend' (fst C R) (pinRows_poly.comp (snd C R)))
  let answer := (optionSome B).comp (snd Q B)
  have machine := optionElimWithInput (body := fun (_ : Pinned) b => some b) local' old answer
  exact machine.of_enc_eq (fun p => by cases h : decideSmall (pinned p) <;> simp [runPinned,h])

def run (f : CNF Nat) : Option Bool := runPinned (f,[])

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) :
    b = true ↔ f.Satisfiable := by
  simpa [CNF.Satisfiable,Fits] using (runPinned_exact (p := (f,[])) hit)

theorem run_poly : ComputableInPolyTime run C O := runPinned_poly.comp (id'.prod (const []))

end CanonicalResidual.CNFPinHall
