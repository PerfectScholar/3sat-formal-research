import ResidualBinaryTorsoTwoCutNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedWireSingleScopeNative

/-! A single unresolved entry of the four-value profile can encode the
previous single-region hardness result. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SignedSharing (Form Triple rowHolds Source encForm)
open CanonicalResidual.BinaryTorsoPath

def signedRows (t : Triple) : CNF Nat :=
  [[(t.1,true),(t.2.1,false),(t.2.2,false)],[(t.1,false),(t.2.1,true),(t.2.2,true)]]

def cnf (f : Form) : CNF Nat := f.flatMap signedRows

def asQuery (p : Located) : TwoCut.Query :=
  let q := regionQuery p
  (cnf q.1,q.2)

def opposite (p : Located) : Option Bool :=
  TwoCut.valueAt (true,false) (TwoCut.localProfile (asQuery p))

def equalityAnswer (p : Located) : Bool := opposite p == some false

theorem signedRows_exact (t : Triple) (a : Nat → Bool) :
    (signedRows t).eval a = true ↔ rowHolds t a := by
  cases hx : a t.1 <;> cases hy : a t.2.1 <;> cases hz : a t.2.2 <;>
    simp [signedRows,rowHolds,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy,hz]

theorem cnf_exact (f : Form) (a : Nat → Bool) : (cnf f).eval a = true ↔ Source f a := by
  simp only [cnf,CNF.eval_flatMap_eq_true_iff,signedRows_exact,Source]

theorem opposite_exact {p : Located} {b : Bool} (h : opposite p = some b) :
    b = true ↔ Pinned (regionQuery p) := by
  have eq := TwoCut.localProfile_exact h
  simpa [asQuery,TwoCut.admits,cnf_exact,Pinned] using eq

private theorem signedRows_poly : ComputableInPolyTime signedRows SignedSharing.encTriple encCNF := by
  let f := fst encNat (encPair encNat encNat)
  let g := snd encNat (encPair encNat encNat)
  let mk (b : Bool) :=
    cons' (f.prod (const b (encOut := encBool)))
      (cons' (g.fst'.prod (const (!b) (encOut := encBool)))
        (cons' (g.snd'.prod (const (!b) (encOut := encBool))) (const ([] : Clause Nat))))
  exact cons' (mk true) (cons' (mk false) (const ([] : CNF Nat)))

private theorem cnf_poly : ComputableInPolyTime cnf encForm encCNF :=
  flatMapWithInput (f := fun (_ : Form) t => signedRows t) id'
    (signedRows_poly.comp (snd encForm SignedSharing.encTriple))

theorem asQuery_poly : ComputableInPolyTime asQuery encoding (encPair encCNF (encPair encNat encNat)) :=
  (cnf_poly.comp regionQuery_poly.fst').prod regionQuery_poly.snd'

theorem opposite_poly : ComputableInPolyTime opposite encoding (encOption encBool) := by
  have profile := TwoCut.localProfile_poly.comp asQuery_poly
  exact profile.snd'.fst'

theorem P_eq_NP_of_opposite_cell_total
    (total : ∀ p,Admissible p → (opposite p).isSome = true)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have cost : ComputableInPolyTime equalityAnswer encoding encBool :=
    beq opposite_poly (const (encOut := encOption encBool) (some false))
  apply P_eq_NP_of_regionEquality_solver equalityAnswer cost _ enc
  intro p promised
  cases h : opposite p with
  | none =>
    have impossible := total p promised
    rw [h] at impossible
    cases impossible
  | some b =>
    have spec := opposite_exact h
    rw [Wires.RoleExpansion.all_models_equal_iff_no_pinned]
    cases b
    · simpa [equalityAnswer,h] using not_congr spec
    · simpa [equalityAnswer,h] using not_congr spec

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
