import ResidualCNFParityEliminationConditionalHullPair

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.AffineAbsorption (State)
open CanonicalResidual.AffineFrameConsequences (hull hull_poly)

set_option maxHeartbeats 2800000
set_option maxRecDepth 9300
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev Ls := encList L
private abbrev Q := encPair L L
private abbrev Qs := encList Q
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev U := encPair S Q
private abbrev P := encParityCNF
private abbrev O := encOption B

theorem withPair_poly :
    ComputableInPolyTime (fun p : CNF Nat × Query => withPair p.1 p.2) (encPair C Q) C := by
  let input := snd C Q
  let right := withUnit_poly.comp ((fst C Q).prod input.snd')
  have compute := withUnit_poly.comp (right.prod input.fst')
  exact compute.of_enc_eq (fun _ => by unfold withPair; rfl)

theorem slice_poly : ComputableInPolyTime (fun p : State × Query => slice p.1 p.2) U G := by
  let state := fst S Q
  let focus := snd S Q
  let narrowed := withPair_poly.comp (state.snd'.prod focus)
  have compute := listAppend' state.fst' (hull_poly.comp narrowed)
  exact compute.of_enc_eq (fun _ => by unfold slice; rfl)

theorem rejects_poly : ComputableInPolyTime (fun p : State × Query => rejects p.1 p.2) U B := by
  have compute := bool_not.comp (XORSAT.computableInPolyTime_solve.comp slice_poly)
  exact compute.of_enc_eq (fun _ => by unfold rejects; rfl)

theorem ordered_poly : ComputableInPolyTime ordered Ls Qs := by
  let args := encPair Ls L
  let prev := fst args L
  let curr := snd args L
  have selected := filterWithInput (test := fun (p : List (Literal Nat) × Literal Nat) v =>
    decide (p.2.1 < v.1)) (fst Ls L) (binary_lt' prev.snd'.fst' curr.fst')
  have one := mapWithInput (f := fun (p : List (Literal Nat) × Literal Nat) v => (p.2,v))
    selected (prev.snd'.prod curr)
  have compute := flatMapWithInput (f := fun (ps : List (Literal Nat)) u =>
    (ps.filter fun v => decide (u.1 < v.1)).map (u, ·)) id' one
  exact compute.of_enc_eq (fun _ => by unfold ordered; rfl)

theorem queries_poly : ComputableInPolyTime queries S Qs := by
  have compute := ordered_poly.comp phases_poly
  exact compute.of_enc_eq (fun _ => by unfold queries; rfl)

private theorem deny_poly : ComputableInPolyTime deny Q BatchBinary.encRow := by
  let left := fst L L
  let right := snd L L
  let x := left.fst'.prod (bool_not.comp left.snd')
  let y := right.fst'.prod (bool_not.comp right.snd')
  exact cons' x (cons' y (const ([] : Clause Nat)))

private theorem emit_poly : ComputableInPolyTime (fun p : State × Query => emit p.1 p.2) U C := by
  let row := deny_poly.comp (snd S Q)
  have compute := rejects_poly.ite (cons' row (const (encOut := C) ([] : CNF Nat))) (const [])
  exact compute.of_enc_eq (fun _ => by unfold emit; rfl)

theorem learn_poly : ComputableInPolyTime learn S C :=
  flatMapWithInput (f := emit) queries_poly emit_poly

theorem enrich_poly : ComputableInPolyTime enrich S S := by
  have compute := (fst G C).prod (listAppend' learn_poly (snd G C))
  exact compute.of_enc_eq (fun _ => by unfold enrich; rfl)

theorem settle_poly (k : Nat) : ComputableInPolyTime (settle k) S O := by
  have pack : ComputableInPolyTime (fun s : State => (s,hull s.2)) S (encPair S G) :=
    id'.prod (hull_poly.comp (snd G C))
  have compute := ((AffineRelativeBasis.solveGiven_poly k).comp pack).comp enrich_poly
  exact compute.of_enc_eq (fun _ => by unfold settle; rfl)

theorem specialize_poly (k : Nat) : ComputableInPolyTime (specialize k) P O := by
  have compute := shapeCheck_poly.ite ((settle_poly k).comp Fundamental.prepare_poly)
    (const (encOut := O) none)
  exact compute.of_enc_eq (fun _ => by unfold specialize; rfl)

def run (k : Nat) (f : ParityCNF) : Option Bool :=
  (specialize k f).orElse (fun _ => ConditionalHull.run k f)

theorem run_exact {k : Nat} {f : ParityCNF} {b : Bool} (hit : run k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  cases head : specialize k f with
  | none => exact ConditionalHull.run_exact (by simpa [run,head] using hit)
  | some value =>
    have same : value = b := by simpa [run,head] using hit
    subst b
    exact specialize_exact head

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) P O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (specialize_poly k) (ConditionalHull.run_poly k)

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

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.ConditionalHull.Pair
