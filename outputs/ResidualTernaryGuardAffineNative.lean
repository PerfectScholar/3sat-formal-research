import ResidualTernaryGuardAffineFixedPoint

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin.AffineRows (encEqn encSystem)
open PhaseJoin.AffineWidthTwo (alternatives_poly supports_poly)
open CanonicalResidual.SemanticSupport

private abbrev F := encCNF
private abbrev C := BatchBinary.encRow
private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev E := encSystem
private abbrev L := encPair (encPair F V) encBank
private abbrev P := encPair L E
private abbrev O := encOption B

theorem render_poly : ComputableInPolyTime render encEqn F := by
  let vars := encAffineEquation_vars_polyTime encNat id'
  let bit := encAffineEquation_rhs_polyTime encNat id'
  let n := (length_list N).comp vars
  let x := listHeadDWithInput vars (const 0)
  let y := listHeadDWithInput ((listTail N).comp vars) (const 0)
  let unit := cons' (cons' (x.prod bit) (const ([] : Clause Nat))) (const ([] : Form))
  let first := cons' (x.prod (const (encOut := B) false)) (cons' (y.prod (bool_not.comp bit)) (const ([] : Clause Nat)))
  let second := cons' (x.prod (const (encOut := B) true)) (cons' (y.prod bit) (const ([] : Clause Nat)))
  let pair := cons' first (cons' second (const ([] : Form)))
  let empty := bit.ite (const (encOut := F) ([[]] : Form)) (const ([] : Form))
  have code := (decide_eq' n (const 0)).ite empty
    ((decide_eq' n (const 1)).ite unit ((decide_eq' n (const 2)).ite pair (const ([] : Form))))
  apply code.of_enc_eq
  rintro ⟨_ | ⟨x,_ | ⟨y,_ | ⟨z,more⟩⟩⟩,b⟩ <;> cases b <;> rfl

theorem candidates_poly : ComputableInPolyTime candidates V E :=
  flatMapWithInput supports_poly (alternatives_poly.comp (snd V V))

theorem fromBinary_poly : ComputableInPolyTime (fun p : Names × Form => fromBinary p.1 p.2) (encPair V F) E := by
  let arg := encPair V F
  let rows := candidates_poly.comp (fst V F)
  let test := JointPivot.implies_poly.comp ((fst arg encEqn).snd'.prod (render_poly.comp (snd arg encEqn)))
  exact filterWithInput rows test

theorem oppositePins_poly : ComputableInPolyTime oppositePins C E := by
  have eqn : ComputableInPolyTime (fun p : Names × Bool => AffineEquation.mk p.1 p.2)
      (encPair V B) encEqn := by fun_prop
  let l := BatchBinary.encLit
  have one : ComputableInPolyTime (fun t : Literal Nat => (⟨[t.1],!t.2⟩ : Eqn)) l encEqn :=
    eqn.comp ((cons' (fst N B) (const ([] : Names))).prod (bool_not.comp (snd N B)))
  exact map one

theorem affineImplies_poly : ComputableInPolyTime (fun p : Equations × Clause Nat => affineImplies p.1 p.2)
    (encPair E C) B :=
  bool_not.comp (XORSAT.computableInPolyTime_solve.comp
    (listAppend' (oppositePins_poly.comp (snd E C)) (fst E C)))

theorem extend_poly : ComputableInPolyTime (fun p : (Names × Equations) × Form => extend p.1.1 p.1.2 p.2)
    (encPair (encPair V E) F) E := by
  let h := fst (encPair V E) F
  exact listAppend' h.snd' (fromBinary_poly.comp (h.fst'.prod (snd (encPair V E) F)))

theorem exchange_poly : ComputableInPolyTime (fun p : Form × (Form × Equations) => exchange p.1 p.2.1 p.2.2)
    (encPair F (encPair F E)) F := by
  let arg := encPair F (encPair F E)
  let left := fst arg C
  let row := snd arg C
  let valid := affineImplies_poly.comp (left.snd'.snd'.prod row)
  exact filterWithInput (fst F (encPair F E)) (bool_or' (contains left.snd'.fst' row) valid)

set_option maxHeartbeats 1500000 in
theorem step_poly : ComputableInPolyTime (fun p : Plan × Form => step p.1 p.2) (encPair P F) F := by
  let p := fst P F
  let next := Learning.cycle_poly.comp (p.fst'.prod (snd P F))
  let h := snd P F
  let pend := extend_poly.comp ((p.fst'.fst'.snd'.prod p.snd').prod h)
  let data := p.fst'.fst'.fst'.prod (h.prod pend)
  have merged := exchange_poly.comp' (encMid := encPair F (encPair F E)) data
  exact (merged.comp' (encMid := encPair P F) (p.prod next)).of_enc_eq (fun _ => rfl)

private abbrev InputEncoding := encPair encState E

theorem close_poly : ComputableInPolyTime (fun p : State × Equations => close p.1 p.2) InputEncoding F := by
  let s := fst encState E
  let par := (Learning.plan_poly.comp s).prod (snd encState E)
  let pool := par.fst'.fst'.fst'
  exact iterateWith (par := fun p : State × Equations => plan p.1 p.2) (step := step)
    par ((length_list C).comp pool) (Learning.initial_poly.comp s) step_poly pool.polyBounded_length
    (fun p i _ => length_encList_sublist C (rounds_bounded p.1 p.2 i))

theorem sourceEquations_poly : ComputableInPolyTime sourceEquations F E :=
  ParityCatalog.extract_poly.comp BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize_poly

set_option maxHeartbeats 1500000 in
theorem state_poly : ComputableInPolyTime state F encState := by
  let up := prepare_poly.prod sourceEquations_poly
  let bank := (fst encState E).snd'
  exact ((close_poly.prod bank).comp' (encMid := InputEncoding) up).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt F O :=
  (Learning.finish_poly.comp' (encMid := encState) state_poly).of_enc_eq (fun _ => rfl)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) F O := by
  have code := optionElimWithInput (body := fun (_ : Form) b => some b) attempt_poly
    (Learning.decideCNF_poly k cap) ((optionSome B).comp (snd F B))
  exact code.of_enc_eq fun f => by cases h : attempt f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange
