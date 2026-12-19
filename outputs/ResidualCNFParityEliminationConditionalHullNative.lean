import ResidualCNFParityEliminationConditionalHull

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.AffineFrameConsequences (hull hull_poly)

set_option maxHeartbeats 2900000
set_option maxRecDepth 9300
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev U := encPair S L
private abbrev P := encParityCNF
private abbrev O := encOption B

theorem withUnit_poly :
    ComputableInPolyTime (fun p : CNF Nat × Literal Nat => withUnit p.1 p.2) (encPair C L) C := by
  let literal := snd C L
  let row := cons' literal (const ([] : Clause Nat))
  exact cons' row (fst C L)

theorem slice_poly :
    ComputableInPolyTime (fun p : State × Literal Nat => slice p.1 p.2) U G := by
  let state := fst S L
  let focus := snd S L
  let narrowed := withUnit_poly.comp (state.snd'.prod focus)
  have compute := listAppend' state.fst' (hull_poly.comp narrowed)
  exact compute.of_enc_eq (fun _ => by unfold slice; rfl)

theorem rejects_poly :
    ComputableInPolyTime (fun p : State × Literal Nat => rejects p.1 p.2) U B := by
  have compute := bool_not.comp (XORSAT.computableInPolyTime_solve.comp slice_poly)
  exact compute.of_enc_eq (fun _ => by unfold rejects; rfl)

theorem phases_poly : ComputableInPolyTime phases S (encList L) := by
  let identity : ComputableInPolyTime (id : Nat → Nat) N N := id'
  let bit (b : Bool) := identity.prod (const (encOut := B) b)
  let signed := cons' (bit false) (cons' (bit true) (const ([] : List (Literal Nat))))
  have compute := (CanonicalResidual.NAE.listFlatMap_poly signed).comp
    ((CNF.computableInPolyTime_distinctVars N).comp (snd G C))
  exact compute.of_enc_eq (fun _ => by unfold phases; rfl)

private theorem emit_poly :
    ComputableInPolyTime (fun p : State × Literal Nat => emit p.1 p.2) U C := by
  let query := snd S L
  let lit := query.fst'.prod (bool_not.comp query.snd')
  let row := cons' lit (const ([] : Clause Nat))
  have compute := rejects_poly.ite (cons' row (const (encOut := C) ([] : CNF Nat)))
    (const [])
  exact compute.of_enc_eq (fun _ => by unfold emit; rfl)

theorem learn_poly : ComputableInPolyTime learn S C :=
  flatMapWithInput (f := emit) phases_poly emit_poly

theorem enrich_poly : ComputableInPolyTime enrich S S := by
  have compute := (fst G C).prod (listAppend' learn_poly (snd G C))
  exact compute.of_enc_eq (fun _ => by unfold enrich; rfl)

theorem settle_poly (k : Nat) : ComputableInPolyTime (settle k) S O := by
  let learned := enrich_poly
  let background := hull_poly.comp ((snd G C).comp learned)
  have compute := (AffineRelativeBasis.solveGiven_poly k).comp (learned.prod background)
  exact compute.of_enc_eq (fun _ => by unfold settle; rfl)

theorem specialize_poly (k : Nat) : ComputableInPolyTime (specialize k) P O := by
  have compute := shapeCheck_poly.ite ((settle_poly k).comp Fundamental.prepare_poly)
    (const (encOut := O) none)
  exact compute.of_enc_eq (fun _ => by unfold specialize; rfl)

def run (k : Nat) (f : ParityCNF) : Option Bool :=
  (specialize k f).orElse (fun _ => Contraction.Incident.run k f)

theorem run_exact {k : Nat} {f : ParityCNF} {b : Bool} (hit : run k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  cases head : specialize k f with
  | none => exact Contraction.Incident.run_exact (by simpa [run,head] using hit)
  | some value =>
    have same : value = b := by simpa [run,head] using hit
    subst b
    exact specialize_exact head

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) P O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (specialize_poly k) (Contraction.Incident.run_poly k)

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
  have compute := optionElimWithInput (body := fun (_ : CNF Nat) g => run k g)
    compileVisible_poly (const none) ((run_poly k).comp (snd C P))
  exact compute.of_enc_eq (fun f => by unfold runRaw; cases compileVisible f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull
