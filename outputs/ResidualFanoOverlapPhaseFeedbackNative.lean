import ResidualFanoOverlapPhaseFeedbackSound

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open Projection (packet)

set_option maxHeartbeats 1450000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev T := encPair N (encPair N N)
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev P := encPair S N
private abbrev PS := encList P
private abbrev F := encPair C PS
private abbrev E := encPair L R
private abbrev ES := encList E
private abbrev Q := encPair (encPair C R) ES
private abbrev X := encPair Q R
private abbrev Y := encPair ES R
private abbrev Z := encPair PS R
private abbrev H := encPair C SS

private theorem signs_poly : ComputableInPolyTime signs N R :=
  cons' (id'.prod (const false)) (cons' (id'.prod (const true)) (const []))

theorem deck_poly : ComputableInPolyTime deck PS R :=
  (NAE.listFlatMap_poly signs_poly).comp ((AutarkyProfile.dedup_poly N).comp (map (snd S N)))

private theorem gateAt_poly (b : Bool) :
    ComputableInPolyTime (fun p : Located => (binaryBody (p.1,b)).map fun r => ((p.2,b),r)) P ES := by
  have body := binaryBody_poly.comp ((fst S N).prod (const b))
  let stored := (fst P R).snd'.prod (const (encOut := B) b)
  exact mapWithInput (f := fun (p : Located) (r : Clause Nat) => ((p.2,b),r)) body (stored.prod (snd P R))

theorem gateRows_poly : ComputableInPolyTime gateRows PS ES := by
  have single : ComputableInPolyTime
      (fun p : Located => [false,true].flatMap fun b => (binaryBody (p.1,b)).map fun r => ((p.2,b),r)) P ES :=
    (listAppend' (gateAt_poly false) (gateAt_poly true)).of_enc_eq (fun _ => by
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil])
  exact NAE.listFlatMap_poly single

theorem plan_poly : ComputableInPolyTime plan F Q :=
  ((ForcedBatch.binary_poly.comp (fst C PS)).prod (deck_poly.comp (snd C PS))).prod
    (gateRows_poly.comp (snd C PS))

theorem units_poly : ComputableInPolyTime units R C :=
  map (cons' id' (const []))

theorem activeRows_poly : ComputableInPolyTime activeRows Y C := by
  have filterGate : ComputableInPolyTime (fun q : List Gate × Clause Nat =>
      q.1.filter fun e => q.2.contains e.1) Y ES :=
    filterWithInput (test := fun (p : List Gate × Clause Nat) (e : Gate) => p.2.contains e.1)
      (fst ES R) (contains (fst Y E).snd' (snd Y E).fst')
  exact (map (snd L R)).comp filterGate

theorem basis_poly : ComputableInPolyTime (fun q : Plan × Clause Nat => basis q.1 q.2) X C := by
  let pl := fst Q R
  let marks := snd Q R
  have append := listAppend' pl.fst'.fst' (units_poly.comp marks)
  exact listAppend' append (activeRows_poly.comp (pl.snd'.prod marks))

theorem step_poly : ComputableInPolyTime (fun q : Plan × Clause Nat => step q.1 q.2) X R := by
  let table := encPair X GuardImplicationTable.encOracle
  let view := fst table L
  let l := snd table L
  let deckPart := (fst X GuardImplicationTable.encOracle).fst'.fst'.snd'
  let prior := contains view.fst'.snd' l
  let derived := unitForced_poly.comp (view.snd'.prod l)
  have check : ComputableInPolyTime (fun q : (Plan × Clause Nat) × GuardImplicationTable.Oracle =>
      q.1.1.1.2.filter fun l => q.1.2.contains l || unitForced (q.2,l)) table R :=
    filterWithInput (test := fun (q : (Plan × Clause Nat) × GuardImplicationTable.Oracle) l =>
      q.1.2.contains l || unitForced (q.2,l)) deckPart (bool_or' prior derived)
  exact check.comp ((id' (encIn := X)).prod (GuardImplicationTable.build_poly.comp basis_poly))

theorem close_poly : ComputableInPolyTime close Q R := by
  let key := (fst (encPair C R) ES).snd'
  have bound : PolyBounded (fun p : Plan => (Q p).length) (fun p => (R p.1.2).length) := key.polyBounded_length
  exact (iterateWith_spec (step := step) (id' (encIn := Q)) ((length_list L).comp key)
    (const (encOut := R) []) step_poly
    (fun p _ marks => (R marks).length ≤ (R p.1.2).length)
    (fun p => length_encList_sublist L (List.nil_sublist p.1.2))
    (fun p _ marks _ _ => length_encList_sublist L (step_bounded p marks))
    (size := fun p => (R p.1.2).length) bound (fun _ _ _ _ h => h)).1

theorem dormant_poly : ComputableInPolyTime dormant Z C := by
  let p := snd Z P
  let marks := (fst Z P).snd'
  have has (b : Bool) := contains marks (p.snd'.prod (const b))
  have keep : ComputableInPolyTime (fun q : List Located × Clause Nat => q.1.filter
      fun p => !(q.2.contains (p.2,false) || q.2.contains (p.2,true))) Z PS :=
    filterWithInput (test := fun (q : List Located × Clause Nat) p =>
      !(q.2.contains (p.2,false) || q.2.contains (p.2,true))) (fst PS R)
      (bool_not.comp (bool_or' (has false) (has true)))
  exact (NAE.listFlatMap_poly (Projection.packet_poly.comp (fst S N))).comp keep

theorem render_poly : ComputableInPolyTime render (encPair F Y) C := by
  let info := snd F Y
  let marks := info.snd'
  let base := listAppend' (fst F Y).fst' (units_poly.comp marks)
  let opened := listAppend' base (activeRows_poly.comp info)
  exact listAppend' opened (dormant_poly.comp ((fst F Y).snd'.prod marks))

attribute [local irreducible] close render in
theorem finish_poly : ComputableInPolyTime finish (encPair F Q) C := by
  let logic := snd F Q
  exact render_poly.comp ((fst F Q).prod (logic.snd'.prod (close_poly.comp logic)))

attribute [local irreducible] frame finish plan in
theorem resolve_poly : ComputableInPolyTime resolve F C :=
  (finish_poly.comp ((id' (encIn := F)).prod plan_poly)).comp (frame_poly.prod (snd C PS))

attribute [local irreducible] catalog exterior locate resolve in
theorem prepare_poly : ComputableInPolyTime prepare C C := by
  have layout : ComputableInPolyTime (fun f : CNF Nat => (f,catalog f)) C H := (id' (encIn := C)).prod catalog_poly
  exact resolve_poly.comp ((exterior_poly.prod (locate_poly.comp (snd C SS))).comp layout)

def solve (f : CNF Nat) : Option Bool := decideSubstituted (prepare f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (decideSubstituted_exact hit).trans (prepare_sat f)

theorem solve_binary {f : CNF Nat} (short : ∀ r ∈ prepare f,r.length ≤ 2) :
    solve f = some (TwoSAT.solve (prepare f)) := by
  have narrow := (ClauseMinimum.narrow_exact _).mpr short
  simp [solve,decideSubstituted,narrow]

attribute [local irreducible] decideSubstituted prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  decideSubstituted_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback
