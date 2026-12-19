import ResidualColourPaletteBoundaryGateWitnessTripleEntry
import ResidualColourPaletteBoundaryGateWitnessSparseNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessTriple

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Bank Scope Setup)
open WitnessPath (Edges)
open WitnessSparse (Links)

set_option maxRecDepth 6500
set_option maxHeartbeats 1650000

private abbrev B := encBool
private abbrev L := encPair encNat B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev E := encList C
private abbrev D := GuardImplicationTable.encRows
private abbrev H := encPair D C
private abbrev S := encPair H R
private abbrev Q := encPair B S
private abbrev O := encOption B
private abbrev Pair := encPair L L
private abbrev Es := encList Pair
private abbrev J := encPair R R
private abbrev Js := encList J
private abbrev G := encPair C Js
private abbrev T := encPair Es G
private abbrev TestCode := encPair T R
private abbrev StepCode := encPair (encPair Es Js) G
private abbrev W := encPair H Es
private abbrev SlotCode := encPair L Pair
private abbrev MaskCode := encPair B (encPair B B)
private abbrev Single := encPair L C
private abbrev Singles := encList Single
private abbrev Rec := encPair MaskCode Single
private abbrev Recs := encList Rec
private abbrev TripleCode := encPair Single (encPair Single Single)
private abbrev PoolCode := encPair Singles (encPair Singles Singles)
private abbrev QueryCode := encPair Es (encPair SlotCode C)
private abbrev I := encPair (encList (encPair (encPair L L) R)) C

private theorem slots_poly : ComputableInPolyTime slots R SlotCode := by
  let first := listHeadDWithInput (id' (encIn := R)) (const (encOut := L) (0,false))
  let rest := listTail L
  let next := listHeadDWithInput rest first
  let last := listHeadDWithInput (rest.comp rest) first
  exact (first.prod (next.prod last)).of_enc_eq (fun _ => rfl)

private theorem mask_poly : ComputableInPolyTime (fun p : (Edges × Slots) × Literal Nat => mask p.1 p.2)
    (encPair (encPair Es SlotCode) L) MaskCode := by
  let q := fst (encPair Es SlotCode) L
  let p := snd (encPair Es SlotCode) L
  let a := contains q.fst' (p.prod q.snd'.fst')
  let b := contains q.fst' (p.prod q.snd'.snd'.fst')
  let c := contains q.fst' (p.prod q.snd'.snd'.snd')
  exact a.prod (b.prod c)

theorem footprint_poly : ComputableInPolyTime footprint (encPair C L) C := by
  let rs := (CanonicalResidual.AutarkyProfile.dedup_poly R).comp (fst C L)
  let p := (fst (encPair C L) R).snd'
  let r := snd (encPair C L) R
  have keep := filterWithInput (test := fun (q : CNF Nat × Literal Nat) r => r.contains q.2)
    rs (contains r p)
  exact listTakeWithInput keep (const 3)

theorem records_poly : ComputableInPolyTime records QueryCode Recs := by
  let job := fst QueryCode L
  let p := snd QueryCode L
  let names := (CanonicalResidual.AutarkyProfile.dedup_poly L).comp (flatten L)
  let masks := mask_poly.comp ((job.fst'.prod job.snd'.fst').prod p)
  let hosts := footprint_poly.comp (job.snd'.snd'.prod p)
  exact mapWithInput (f := fun (q : Query) p => (mask (q.1,q.2.1) p,(p,footprint (q.2.2,p))))
    (names.comp (snd Es (encPair SlotCode C)).snd') (masks.prod (p.prod hosts))

private theorem pool_poly : ComputableInPolyTime pool (encPair Recs MaskCode) Singles := by
  let label := (fst (encPair Recs MaskCode) Rec).snd'
  let e := snd (encPair Recs MaskCode) Rec
  have kept := filterWithInput (test := fun (q : List Record × Mask) e => e.1 == q.2)
    (fst Recs MaskCode) (beq e.fst' label)
  exact (ComputableInPolyTime.map (snd MaskCode Single)).comp kept

private theorem host_poly : ComputableInPolyTime host TripleCode B := by
  let X := encPair TripleCode R
  let Y := encPair X R
  let x := (fst Y R).fst'.snd'
  let y := (fst Y R).snd'
  let z := snd Y R
  let xy := bool_not.comp (beq x y)
  let xz := bool_not.comp (beq x z)
  let yz := bool_not.comp (beq y z)
  have distinct : ComputableInPolyTime (fun p : ((Triple × ChoiceRow) × ChoiceRow) × ChoiceRow =>
      p.1.1.2 != p.1.2 && p.1.1.2 != p.2 && p.1.2 != p.2) (encPair Y R) B :=
    (bool_and' (bool_and' xy xz) yz).of_enc_eq (fun _ => rfl)
  have thirds := anyWithInput (test := fun (q : (Triple × ChoiceRow) × ChoiceRow) z =>
      q.1.2 != q.2 && q.1.2 != z && q.2 != z)
    (fst X R).fst'.snd'.snd'.snd' distinct
  have seconds := anyWithInput (test := fun (q : Triple × ChoiceRow) y =>
      q.1.2.2.2.any fun z => q.2 != y && q.2 != z && y != z)
    (fst TripleCode R).snd'.fst'.snd' thirds
  exact anyWithInput (test := fun (q : Triple) x => q.2.1.2.any fun y =>
    q.2.2.2.any fun z => x != y && x != z && y != z) (fst Single (encPair Single Single)).snd' seconds

private theorem coherent_poly : ComputableInPolyTime coherent (encPair Es TripleCode) B := by
  let pool := fst Es TripleCode
  let items := snd Es TripleCode
  let a := items.fst'.fst'
  let b := items.snd'.fst'.fst'
  let c := items.snd'.snd'.fst'
  let ab := contains pool (a.prod b)
  let ac := contains pool (a.prod c)
  let bc := contains pool (b.prod c)
  have machine := bool_and' (bool_and' (bool_and' ab ac) bc) (host_poly.comp items)
  exact machine.of_enc_eq (fun _ => rfl)

private theorem scan_poly : ComputableInPolyTime scan (encPair Es PoolCode) B := by
  let A := encPair Es PoolCode
  let X := encPair A Single
  let Y := encPair X Single
  let job := fst Y Single
  let x := job.fst'.snd'
  let y := job.snd'
  let z := snd Y Single
  let es := job.fst'.fst'.fst'
  let together := coherent_poly.comp (es.prod (x.prod (y.prod z)))
  have c := anyWithInput (test := fun (q : ((Edges × Pools) × Candidate) × Candidate) z =>
    coherent (q.1.1.1,(q.1.2,q.2,z))) (fst X Single).fst'.snd'.snd'.snd' together
  have b := anyWithInput (test := fun (q : (Edges × Pools) × Candidate) y =>
    q.1.2.2.2.any fun z => coherent (q.1.1,(q.2,y,z))) (fst A Single).snd'.snd'.fst' c
  exact anyWithInput (test := fun (q : Edges × Pools) x => q.2.2.1.any fun y =>
    q.2.2.2.any fun z => coherent (q.1,(x,y,z))) (snd Es PoolCode).fst' b

theorem obstruction_poly : ComputableInPolyTime obstruction QueryCode B := by
  let a := pool_poly.comp (id'.prod (const (encOut := MaskCode) missingA))
  let b := pool_poly.comp (id'.prod (const (encOut := MaskCode) missingB))
  let c := pool_poly.comp (id'.prod (const (encOut := MaskCode) missingC))
  let groups := (a.prod (b.prod c)).comp records_poly
  exact (scan_poly.comp ((fst Es (encPair SlotCode C)).prod groups)).of_enc_eq (fun _ => rfl)

private theorem neighbors_poly : ComputableInPolyTime WitnessSparse.neighbors (encPair G R) C := by
  let base := fst (encPair G R) R
  let dst := snd (encPair G R) R
  let table := base.fst'.snd'
  let first := contains table (base.snd'.prod dst)
  let second := contains table (dst.prod base.snd')
  let near := bool_or' first second
  let someOther := bool_not.comp (beq dst base.snd')
  exact filterWithInput (test := fun (q : WitnessSparse.Graph × ChoiceRow) v =>
    v != q.2 && WitnessSparse.adjacent (q.1.2,(q.2,v))) (fst G R).fst' (bool_and' someOther near)

theorem eligible_poly : ComputableInPolyTime eligible TestCode B := by
  let head := fst T R
  let row := snd T R
  let neighbors := neighbors_poly.comp (head.snd'.prod row)
  let low := unary_le' ((length_list R).comp neighbors) (const 2)
  let three := unary_le' ((length_list L).comp row) (const 3)
  let request := head.fst'.prod ((slots_poly.comp row).prod neighbors)
  let no := bool_not.comp (obstruction_poly.comp request)
  have machine := low.ite (const true) (three.ite no (const false))
  refine machine.of_enc_eq ?_
  intro q
  simp only [eligible,Function.comp_def,decide_eq_true_eq]

private theorem pick_poly : ComputableInPolyTime pick T (encOption R) :=
  findWithInput (test := fun (q : Edges × WitnessSparse.Graph) r => eligible (q,r)) (snd Es G).fst' eligible_poly

attribute [local irreducible] WitnessSparse.fill

theorem advance_poly : ComputableInPolyTime advance StepCode G := by
  let head := fst (encPair Es Js) G
  let state := snd (encPair Es Js) G
  let chosen := pick_poly.comp (head.fst'.prod state)
  let q := fst StepCode R
  let r := snd StepCode R
  let selected := WitnessSparse.fill_poly.comp ((q.fst'.snd'.prod q.snd').prod r)
  have machine := optionElimWithInput (body := fun (q : Step) (r : ChoiceRow) => WitnessSparse.fill ((q.1.2,q.2),r))
    chosen state selected
  refine machine.of_enc_eq ?_
  intro q
  unfold advance
  rfl

private theorem size_mono {g w : WitnessSparse.Graph} (r : g.1.Sublist w.1) (e : g.2.Sublist w.2) :
    (G g).length ≤ (G w).length := by
  have rows : (C g.1).length ≤ (C w.1).length := length_encList_sublist R r
  have edges : (Js g.2).length ≤ (Js w.2).length := length_encList_sublist J e
  simp only [G,encPair_apply,List.length_append,length_frame]
  omega

theorem sweep_poly : ComputableInPolyTime sweep T G := by
  let head := fst (encPair Es Js) G
  let g := snd (encPair Es Js) G
  let fuel := (length_list R).comp g.fst'
  let budget := g.fst'.prod (listAppend' g.snd' head.snd')
  have loop := (iterateWith_spec (step := fun h g => advance (h,g)) head fuel g advance_poly
    (fun (q : Step) _ g => g.1.Sublist q.2.1 ∧ g.2.Sublist (q.2.2 ++ q.1.2))
    (fun q => ⟨List.Sublist.refl _,List.sublist_append_left _ _⟩)
    (fun q _ g _ h => ⟨(advance_rows _).trans h.1,advance_links _ h.2 (List.sublist_append_right _ _)⟩)
    budget.polyBounded_length (fun _ _ _ _ h => size_mono h.1 h.2)).1
  let before := snd Es G
  let cached := WitnessSparse.links_poly.comp before.fst'
  let staged := ((fst Es G).prod cached).prod before
  exact (loop.comp staged).of_enc_eq (fun _ => rfl)

private theorem killed_poly : ComputableInPolyTime WitnessPath.killed (encPair C Es) B := by
  let state := encPair C Es
  let row := encPair state R
  let es := (fst row L).fst'.snd'
  let p := snd row L
  have active := anyWithInput (test := fun (q : WitnessPath.State × ChoiceRow) p => q.1.2.contains (p,p))
    (snd state R) (contains es (p.prod p))
  have missing : ComputableInPolyTime (fun q : WitnessPath.State × ChoiceRow => !(q.2.any fun p => q.1.2.contains (p,p)))
      row B := bool_not.comp active
  exact anyWithInput (test := fun (q : WitnessPath.State) r => !(r.any fun p => q.2.contains (p,p)))
    (fst C Es) missing

theorem finish_poly : ComputableInPolyTime finish W O := by
  let es := snd H Es
  let rs := (fst H Es).snd'
  let bad := killed_poly.comp (rs.prod es)
  let graphBuilder := WitnessSparse.graph_poly
  let endRows := (sweep_poly.comp (es.prod graphBuilder)).fst'
  let empty := (listIsEmpty' R).comp endRows
  let ok := empty.ite (const (encOut := O) (some true)) (const none)
  have machine := bad.ite (const (some false)) ok
  refine machine.of_enc_eq ?_
  intro q
  unfold finish
  rfl

theorem solve_poly : ComputableInPolyTime solve H O := by
  let rs := snd D C
  let es := WitnessPath.close_poly.comp (rs.prod WitnessPath.initial_poly)
  exact (finish_poly.comp (id'.prod es)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] solve WitnessSplit.components

theorem direct_poly : ComputableInPolyTime direct H O := by
  let table := (fst H C).fst'
  let rows := snd H C
  have replies := mapWithInput (f := fun (s : Scope) g => solve (s.1,g))
    WitnessSplit.components_poly (solve_poly.comp (table.prod rows))
  refine (WitnessSeparator.meet_answers_poly.comp replies).of_enc_eq ?_
  intro s
  unfold direct
  rfl

attribute [local irreducible] direct WitnessSplit.trim

theorem attempt_poly : ComputableInPolyTime attempt Q O := by
  let scope := (snd B S).fst'
  let staged := scope.fst'.prod (WitnessSplit.trim_poly.comp scope)
  have machine := (fst B S).ite (const (some false)) (direct_poly.comp staged)
  refine machine.of_enc_eq ?_
  intro q
  unfold attempt
  rfl

theorem run_bank_poly : ComputableInPolyTime runBank E O := by
  let main := attempt_poly.comp (WitnessSplit.prepare_poly.comp (flatten R))
  let keep := (optionSome B).comp (snd E B)
  refine (optionElimWithInput (body := fun (_ : Bank) b => some b)
    main WitnessSparse.run_bank_poly keep).of_enc_eq ?_
  intro b
  unfold runBank
  simp only [Function.comp_def]
  cases attempt (WitnessSplit.prepare b.flatten) <;> rfl

theorem run_poly : ComputableInPolyTime run I O := by
  have lift (runner : Bank → Option Bool) (certificate : ComputableInPolyTime runner E O) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind runner) I O := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => runner b)
      Leaves.compile_poly (const (encOut := O) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessTriple
