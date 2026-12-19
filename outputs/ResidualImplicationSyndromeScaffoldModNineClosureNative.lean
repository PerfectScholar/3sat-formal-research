import ResidualImplicationSyndromeScaffoldModNineClosure
import ResidualImplicationSyndromeScaffoldModNineProjectionNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (Triple)
open Differences (Entry)
open ModThreeDense.Signatures (Trace encTrace)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1900000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev O := encOption B
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev V := encList N
private abbrev F := ModThreeDense.F
private abbrev X := ModThreeDense.encElem
private abbrev FR := ModThreeDense.encRow
private abbrev FS := ModThreeDense.encSystem
private abbrev FI := ModThreeDense.encInput
private abbrev EW := encPair N FR
private abbrev Bank := encList EW
private abbrev P := encPair V FI
private abbrev BR := encPair B R
private abbrev W := encOption BR
private abbrev OR := encOption R
private abbrev Ts := encList (encPair N (encPair N N))

private theorem fromBool_poly : ComputableInPolyTime fromBool B X := ComputableInPolyTime.of_finite _

private theorem pinRow_poly : ComputableInPolyTime (fun p : List Nat × Literal Nat => pinRow p.1 p.2)
    (encPair V L) FR := by
  let labels := fst V L
  let l := snd V L
  let w := (length_list N).comp labels
  let pos := idxOfWithInput labels l.fst'
  let row := Differences.basis_poly.comp (w.prod pos)
  let rhs := fromBool_poly.comp l.snd'
  exact ModThreeDense.rowMk_poly.comp ((ModThreeDense.rowCoeffs_poly.comp row).prod rhs)

theorem restrict_poly : ComputableInPolyTime (fun p : Problem × Clause Nat => restrict p.1 p.2)
    (encPair P R) FI := by
  let q := (fst P R).snd'
  let rows := ModThreeDense.encInput_rows_polyTime q
  let width := ModThreeDense.encInput_width_polyTime q
  let labels := (fst (encPair P R) L).fst'.fst'
  let pin := snd (encPair P R) L
  let each := pinRow_poly.comp (labels.prod pin)
  let extra := mapWithInput (f := fun (p : Problem × Clause Nat) l => pinRow p.1.1 l) (snd P R) each
  exact ModThreeDense.inputMk_poly.comp (width.prod (listAppend' rows extra))

private theorem isConstant_poly : ComputableInPolyTime isConstant EW B := by
  let xs := ModThreeDense.rowCoeffs_poly.comp (snd N FR)
  let test := beq (snd EW X) (const (encOut := X) 0)
  exact allWith test id' xs

private theorem badConstant_poly : ComputableInPolyTime badConstant EW B :=
  bool_and' isConstant_poly (beq (ModThreeDense.rowRhs_poly.comp (snd N FR)) (const (encOut := X) 1))

private theorem constantPin_poly : ComputableInPolyTime constantPin EW R := by
  let rhs := ModThreeDense.rowRhs_poly.comp (snd N FR)
  let legal := bool_not.comp (beq rhs (const (encOut := X) 1))
  let useful := bool_and' isConstant_poly legal
  let l := (fst N FR).prod (beq rhs (const (encOut := X) 2))
  exact useful.ite' (cons' l (const (encOut := R) [])) (const [])

theorem readFacts_poly : ComputableInPolyTime readFacts Bank OR := by
  let invalid := anyWithInput (test := fun (_ : List Entry) e => badConstant e)
    (id' (encIn := Bank)) (badConstant_poly.comp (snd Bank EW))
  let units := (flatten L).comp (map constantPin_poly)
  let pins := (AutarkyProfile.dedup_poly L).comp (listAppend' units Differences.units_poly)
  exact invalid.ite' (const (encOut := OR) none) ((optionSome R).comp pins)

theorem scan_poly : ComputableInPolyTime (fun p : Problem × Clause Nat => scan p.1 p.2) (encPair P R) OR := by
  let args := encPair P R
  let entries := Differences.entries_poly.comp ((fst args encTrace).fst'.fst'.prod (snd args encTrace))
  let prepared := ModThreeDense.Signatures.prepare_poly.comp restrict_poly
  refine (optionElimWithInput (body := fun (p : Problem × Clause Nat) ps =>
    readFacts (Differences.entries p.1.1 ps)) prepared (const (encOut := OR) none)
    (readFacts_poly.comp entries)).of_enc_eq ?_
  rintro ⟨p,known⟩
  unfold scan
  simp only [Function.comp_apply]
  cases ModThreeDense.Signatures.prepare (restrict p known) <;> rfl

private theorem fresh_poly : ComputableInPolyTime (fun p : Clause Nat × Clause Nat => fresh p.1 p.2)
    (encPair R R) R := by
  let args := encPair R R
  let keep := bool_not.comp (contains (fst args L).fst' (snd args L))
  exact filterWithInput (test := fun (p : Clause Nat × Clause Nat) l => !p.1.contains l) (snd R R) keep

private theorem advance_poly : ComputableInPolyTime (fun p : Clause Nat × Option (Clause Nat) => advance p.1 p.2)
    (encPair R OR) W := by
  let args := encPair R OR
  let known := (fst args R).fst'
  let found := snd args R
  let added := fresh_poly.comp (known.prod found)
  let next := listAppend' known added
  let dead := Differences.clash_poly.comp next
  let empty := (listIsEmpty (encA := L)).comp added
  let halt := (optionSome BR).comp ((const (encOut := B) false).prod known)
  let advanceState := (optionSome BR).comp ((const (encOut := B) true).prod next)
  let update := dead.ite' (const (encOut := W) none) (empty.ite' halt advanceState)
  refine (optionElimWithInput (body := fun (p : Clause Nat × Option (Clause Nat)) found => advance p.1 (some found))
    (snd R OR) (const (encOut := W) none) update).of_enc_eq ?_
  rintro ⟨known,found⟩
  cases found <;> rfl

theorem step_poly : ComputableInPolyTime (fun p : Problem × Work => step p.1 p.2) (encPair P W) W := by
  let args := encPair P W
  let p := (fst args BR).fst'
  let s := snd args BR
  let found := scan_poly.comp (p.prod s.snd')
  let revised := advance_poly.comp (s.snd'.prod found)
  let stay := (optionSome BR).comp s
  have body : ComputableInPolyTime (fun p : (Problem × Work) × (Bool × Clause Nat) => step p.1.1 (some p.2))
      (encPair args BR) W := (s.fst'.ite' revised stay).of_enc_eq (by
        rintro ⟨_,⟨active,_⟩⟩
        cases active <;> rfl)
  refine (optionElimWithInput (body := fun (p : Problem × Work) state => step p.1 (some state))
    (snd P W) (const (encOut := W) none) body).of_enc_eq ?_
  rintro ⟨p,(_ | ⟨active,known⟩)⟩
  · rfl
  · cases active <;> rfl

private theorem work_size (p : Problem) {s : Work} (valid : Valid p s) :
    (W s).length ≤ 4 + (P p).length * (4 * (P p).length + 5) := by
  rcases s with _ | ⟨active,pins⟩
  · simp [W]
  · let bits := (P p).length
    have labels : (V p.1).length ≤ bits := length_le_encPair_left V FI p
    have cap : pins.length ≤ bits := (length_bound valid).trans ((length_le_length_encList N p.1).trans labels)
    have each (l : Literal Nat) (used : l ∈ pins) : (L l).length ≤ 2 * bits + 2 := by
      have inScope := valid.2.1 l used
      have size : (N l.1).length ≤ bits := (length_le_encList_of_mem N inScope).trans labels
      rw [show (L l).length = 2 * (N l.1).length + 2 by
        change ((encPair N B) l).length = _
        rw [length_encPair]
        rfl]
      omega
    have clauses : (R pins).length ≤ bits * (2 * (2 * bits + 2) + 1) :=
      (length_encList_le L pins each).trans (Nat.mul_le_mul_right _ cap)
    have eq : 2*(2*bits+2)+1 = 4*bits+5 := by omega
    rw [eq] at clauses
    have workLength : (W (some (active,pins))).length = 4 + (R pins).length := by
      simp only [W,encOption_some,List.length_cons,BR,length_encPair,encBool_apply,List.length_nil]
      omega
    change (W (some (active,pins))).length ≤ 4 + bits * (4 * bits + 5)
    rw [workLength]
    exact Nat.add_le_add_left clauses 4

theorem close_poly : ComputableInPolyTime close P W := by
  let fuel := unary_add' ((length_list N).comp (fst V FI)) (const 1)
  let initial := const (encIn := P) (encOut := W) (some (true,[]))
  have bound : PolyBounded (fun p : Problem => (P p).length)
      (fun p => 4 + (P p).length * (4*(P p).length+5)) := by
    exact (PolyBounded.const 4).add
      (PolyBounded.self.mul (((PolyBounded.const 4).mul PolyBounded.self).add (.const 5)))
  have base (p : Problem) : Valid p (some (true,[])) := ⟨by simp,by simp [Scoped],rfl⟩
  exact (iterateWith_spec (step := step) (id' (encIn := P)) fuel initial step_poly
    (fun p _ w => Valid p w) base
    (fun p _ _ _ good => step_valid p good) bound (fun p _ _ _ good => work_size p good)).1

theorem prepare_poly : ComputableInPolyTime prepare C (encOption P) := by
  let projected := ModNineDense.Projection.project_poly.comp Nine.compile9_poly
  let ctx := fst Ts FI
  let cast := (collectColumns_poly.comp ctx).prod (snd Ts FI)
  exact (optionMapWithInput (f := fun (ts : List Triple) q => (columns ts,q)) projected cast).comp recover_poly

theorem learn_poly : ComputableInPolyTime learn C OR := by
  let result := close_poly.comp (snd C P)
  let pins := optionMapWithInput (f := fun (_ : CNF Nat × Problem) (state : Bool × Clause Nat) => state.2)
    result (snd (encPair C P) BR).snd'
  refine (optionElimWithInput (body := fun (_ : CNF Nat) p => (close p).map Prod.snd)
    prepare_poly (const (encOut := OR) none) pins).of_enc_eq ?_
  intro f
  unfold learn
  cases prepare f <;> rfl

theorem finish_poly (k cap : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × Clause Nat => finish k cap p.1 p.2) (encPair C R) O := by
  let f := fst C R
  let pins := snd C R
  let direct := (Projection.decideCNF_poly k cap).comp f
  let extended := listAppend' f (Differences.pinRows_poly.comp pins)
  let first := (Projection.decideCNF_poly k cap).comp extended
  let second := optionElimWithInput (body := fun (_ : CNF Nat × Clause Nat) b => some b)
    first direct ((optionSome B).comp (snd (encPair C R) B))
  let empty := (listIsEmpty (encA := L)).comp pins
  refine (empty.ite' direct second).of_enc_eq ?_
  rintro ⟨f,pins⟩
  unfold finish
  simp only [Function.comp_apply]
  cases pins.isEmpty <;> cases Projection.decideCNF k cap (f ++ ProjectedPins.units pins) <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C O :=
  optionElimWithInput (body := finish k cap) learn_poly (const (some false)) (finish_poly k cap)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure
