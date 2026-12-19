import ResidualColourPaletteBoundaryGateWitnessSparseEntry
import ResidualColourPaletteBoundaryGateWitnessPathNative

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Bank Scope Table Setup)
open WitnessPath (Edges)

set_option maxRecDepth 6500
set_option maxHeartbeats 1720000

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
private abbrev StepCode := encPair Js G
private abbrev FillCode := encPair StepCode R
private abbrev Cand := encPair (encPair G R) J
private abbrev W := encPair H Es
private abbrev I := encPair (encList (encPair (encPair L L) R)) C

private theorem live_row_poly : ComputableInPolyTime liveRow (encPair Es R) R := by
  let es := (fst (encPair Es R) L).fst'
  let p := snd (encPair Es R) L
  exact filterWithInput (test := fun (q : Edges × Row) p => q.1.contains (p,p))
    (snd Es R) (contains es (p.prod p))

theorem live_rows_poly : ComputableInPolyTime liveRows (encPair C Es) C := by
  let es := (fst (encPair C Es) R).snd'
  let row := snd (encPair C Es) R
  have scan := mapWithInput (f := fun (q : CNF Nat × Edges) r => liveRow (q.2,r))
    (fst C Es) (live_row_poly.comp (es.prod row))
  exact ((CanonicalResidual.AutarkyProfile.dedup_poly R).comp scan).of_enc_eq (fun _ => rfl)

theorem links_poly : ComputableInPolyTime links C Js := by
  let job := encPair C R
  let src := fst job R
  let dst := snd job R
  let test := bool_not.comp (beq dst src.snd')
  have others := filterWithInput (test := fun (q : CNF Nat × Row) r => r != q.2) (fst C R) test
  have emit := mapWithInput (f := fun (q : CNF Nat × Row) r => (q.2,r)) others (src.snd'.prod dst)
  exact flatMapWithInput (f := fun (q : CNF Nat) r => (q.filter (· != r)).map (r, ·))
    (id' : ComputableInPolyTime id C C) emit

private theorem conflict_poly : ComputableInPolyTime conflict (encPair D J) B := by
  let test := encPair (encPair D J) L
  let source := fst (encPair D J) L
  let outer := (fst test L)
  let p := outer.snd'
  let l := snd test L
  let compatibility := WitnessSeparator.compatible_with_poly.comp ((outer.fst'.fst'.prod p).prod l)
  have row := allWithInput (test := fun (q : (Table × Link) × Literal Nat) l =>
    WitnessSeparator.compatibleWith ((q.1.1,q.2),l)) source.snd'.snd' compatibility
  have all := allWithInput (test := fun (q : Table × Link) p =>
    q.2.2.all fun l => WitnessSeparator.compatibleWith ((q.1,p),l)) (snd D J).fst' row
  exact (bool_not.comp all).of_enc_eq (fun _ => rfl)

theorem graph_poly : ComputableInPolyTime graph W G := by
  let r := snd (encPair D C) J
  let owner := (fst (encPair D C) J).fst'
  have retained := filterWithInput (test := fun (p : Table × CNF Nat) e => conflict (p.1,e))
    (links_poly.comp (snd D C)) (conflict_poly.comp (owner.prod r))
  let transformed := (fst H Es).fst'.prod
    (live_rows_poly.comp ((fst H Es).snd'.prod (snd H Es)))
  have machine := ((snd D C).prod retained).comp transformed
  exact machine.of_enc_eq (fun _ => rfl)

private theorem adjacent_poly : ComputableInPolyTime adjacent (encPair Js J) B := by
  let p := snd Js J
  let ls := fst Js J
  exact bool_or' (contains ls p) (contains ls (p.snd'.prod p.fst'))

private theorem neighbors_poly : ComputableInPolyTime neighbors (encPair G R) C := by
  let base := fst (encPair G R) R
  let dst := snd (encPair G R) R
  let edge := adjacent_poly.comp (base.fst'.snd'.prod (base.snd'.prod dst))
  let someOther := bool_not.comp (beq dst base.snd')
  exact filterWithInput (test := fun (q : Graph × Row) v => v != q.2 && adjacent (q.1.2,(q.2,v)))
    (fst G R).fst' (bool_and' someOther edge)

private theorem pick_poly : ComputableInPolyTime pick G (encOption R) := by
  let small := unary_le' ((length_list R).comp neighbors_poly) (const 2)
  exact findWithInput (test := fun (g : Graph) r => decide ((neighbors (g,r)).length ≤ 2))
    (fst C Js) small

private theorem remaining_poly : ComputableInPolyTime remaining (encPair G R) C := by
  let base := fst (encPair G R) R
  let dst := snd (encPair G R) R
  exact filterWithInput (test := fun (q : Graph × Row) r => r != q.2)
    (fst G R).fst' (bool_not.comp (beq dst base.snd'))

private theorem keep_poly : ComputableInPolyTime keep Cand B := by
  let base := fst (encPair G R) J
  let new := snd (encPair G R) J
  let old := base.fst'.snd'
  let pivot := base.snd'
  let leftAway := bool_not.comp (beq new.fst' pivot)
  let rightAway := bool_not.comp (beq new.snd' pivot)
  let oldEdge := adjacent_poly.comp (old.prod new)
  let leftEdge := adjacent_poly.comp (old.prod (pivot.prod new.fst'))
  let rightEdge := adjacent_poly.comp (old.prod (pivot.prod new.snd'))
  let permits := bool_or' oldEdge (bool_and' leftEdge rightEdge)
  have machine := bool_and' (bool_and' leftAway rightAway) permits
  refine machine.of_enc_eq ?_
  intro q
  simp only [keep,Function.comp_def,Bool.and_assoc]
  rfl

theorem fill_poly : ComputableInPolyTime fill FillCode G := by
  let base := fst StepCode R
  let pick := snd StepCode R
  let pair := base.snd'.prod pick
  let stored := base.fst'
  let query := (fst FillCode J).snd'
  let g := (fst FillCode J).fst'.snd'
  let candidate := snd FillCode J
  have keepRows := remaining_poly.comp pair
  have keepLinks := filterWithInput (test := fun (q : FillJob) e => keep ((q.1.2,q.2),e))
    stored (keep_poly.comp ((g.prod query).prod candidate))
  exact (keepRows.prod keepLinks).of_enc_eq (fun _ => rfl)

private theorem advance_poly : ComputableInPolyTime advance StepCode G := by
  let state := snd Js G
  have machine := optionElimWithInput (body := fun (q : Links × Graph) (r : Row) => fill (q,r))
    (pick_poly.comp state) state fill_poly
  refine machine.of_enc_eq ?_
  intro q
  unfold advance
  rfl

private theorem graph_size_mono {g w : Graph} (r : g.1.Sublist w.1) (e : g.2.Sublist w.2) :
    (G g).length ≤ (G w).length := by
  have rows : (C g.1).length ≤ (C w.1).length := length_encList_sublist R r
  have edges : (Js g.2).length ≤ (Js w.2).length := length_encList_sublist J e
  simp only [G,encPair_apply,List.length_append,length_frame]
  omega

theorem sweep_poly : ComputableInPolyTime sweep G G := by
  let qRows := (snd Js G).fst'
  let qEdges := (snd Js G).snd'
  let fuel := (length_list R).comp qRows
  let budget := qRows.prod (listAppend' qEdges (fst Js G))
  have loop := (iterateWith_spec (step := fun full g => advance (full,g)) (fst Js G) fuel (snd Js G) advance_poly
    (fun (q : Links × Graph) _ g => g.1.Sublist q.2.1 ∧ g.2.Sublist (q.2.2 ++ q.1))
    (fun q => ⟨List.Sublist.refl _,List.sublist_append_left _ _⟩)
    (fun q _ g _ h => by
      refine ⟨(advance_rows q.1 g).trans h.1,?_⟩
      cases pivot : pick g with
      | none => simpa only [advance,pivot,Option.elim_none] using h.2
      | some p =>
        have sub : (advance (q.1,g)).2.Sublist q.1 := by
          simpa only [advance,pivot,Option.elim_some,fill] using
            (List.filter_sublist (l := q.1) (p := fun e => keep ((g,p),e)))
        exact sub.trans (List.sublist_append_right _ _))
    budget.polyBounded_length (fun _ _ _ _ h => graph_size_mono h.1 h.2)).1
  let prep := (links_poly.comp (fst C Js)).prod id'
  exact (loop.comp prep).of_enc_eq (fun _ => rfl)

private theorem killed_poly : ComputableInPolyTime WitnessPath.killed (encPair C Es) B := by
  let state := encPair C Es
  let row := encPair state R
  let es := (fst row L).fst'.snd'
  let p := snd row L
  have active := anyWithInput (test := fun (q : WitnessPath.State × Row) p => q.1.2.contains (p,p))
    (snd state R) (contains es (p.prod p))
  have missing : ComputableInPolyTime (fun q : WitnessPath.State × Row => !(q.2.any fun p => q.1.2.contains (p,p)))
      row B := bool_not.comp active
  exact anyWithInput (test := fun (q : WitnessPath.State) r => !(r.any fun p => q.2.contains (p,p)))
    (fst C Es) missing

theorem finish_poly : ComputableInPolyTime finish W O := by
  let rows := (fst H Es).snd'
  let es := snd H Es
  let bad := killed_poly.comp (rows.prod es)
  let after := (sweep_poly.comp graph_poly).fst'
  let empty := (listIsEmpty' R).comp after
  let verdict := empty.ite (const (encOut := O) (some true)) (const none)
  have machine := bad.ite (const (some false)) verdict
  refine machine.of_enc_eq ?_
  intro q
  unfold finish
  rfl

theorem solve_poly : ComputableInPolyTime solve H O := by
  let rows := snd D C
  let saturated := WitnessPath.close_poly.comp (rows.prod WitnessPath.initial_poly)
  exact (finish_poly.comp (id'.prod saturated)).of_enc_eq (fun _ => rfl)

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
    main WitnessPath.run_bank_poly keep).of_enc_eq ?_
  intro b
  unfold runBank
  simp only [Function.comp_def]
  cases attempt (WitnessSplit.prepare b.flatten) <;> rfl

theorem run_poly : ComputableInPolyTime run I O := by
  have lift (decideBank : Bank → Option Bool) (certificate : ComputableInPolyTime decideBank E O) :
      ComputableInPolyTime (fun q : Input => (Leaves.compile q).bind decideBank) I O := by
    let finish := certificate.comp (snd I E)
    have machine := optionElimWithInput (body := fun (_ : Input) b => decideBank b)
      Leaves.compile_poly (const (encOut := O) none) finish
    exact machine.of_enc_eq (fun q => by cases Leaves.compile q <;> rfl)
  exact (lift runBank run_bank_poly).of_enc_eq (fun _ => rfl)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessSparse
