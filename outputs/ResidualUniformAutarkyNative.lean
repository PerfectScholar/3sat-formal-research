import ResidualUniformAutarky
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops

/-! Native polynomial bounds for maximality scans and their outer saturation. -/
namespace CanonicalResidual.UniformAutarky

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encNames := encList encNat
private abbrev encIn := encPair encCNF encNames

theorem member_poly :
    ComputableInPolyTime (fun p : List Nat × Nat => p.1.contains p.2)
      (encPair encNames encNat) encBool := by
  let input := encPair encNames encNat
  have eq : ComputableInPolyTime (fun p : (List Nat × Nat) × Nat => p.1.2 == p.2)
      (encPair input encNat) encBool := beq (fst input encNat).snd' (snd input encNat)
  have h := anyWithInput (test := fun (q : List Nat × Nat) v => q.2 == v) (fst encNames encNat) eq
  exact h.of_enc_eq fun p => congrArg encBool (List.contains_eq_any_beq (l := p.1) (a := p.2))

private abbrev encQuery := encPair encNames encRow

private theorem selected_poly :
    ComputableInPolyTime (fun p : (List Nat × Clause Nat) × Literal Nat => p.1.1.contains p.2.1)
      (encPair encQuery encLit) encBool :=
  member_poly.comp ((fst encQuery encLit).fst'.prod (snd encQuery encLit).fst')

private theorem touches_poly :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => touches p.1 p.2) encQuery encBool :=
  anyWithInput (snd encNames encRow) selected_poly

private theorem pays_poly (b : Bool) :
    ComputableInPolyTime (fun p : List Nat × Clause Nat => pays p.1 b p.2) encQuery encBool := by
  have matched : ComputableInPolyTime (fun p : (List Nat × Clause Nat) × Literal Nat => b == p.2.2)
      (encPair encQuery encLit) encBool := beq (const b) (snd encQuery encLit).snd'
  exact anyWithInput (snd encNames encRow) (bool_and' selected_poly matched)

theorem touchesAt_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => CommonPivot.touches p.1 p.2)
      (encPair encNat encRow) encBool := by
  let input := encPair encNat encRow
  have match_ : ComputableInPolyTime (fun p : (Nat × Clause Nat) × Literal Nat => p.2.1 == p.1.1)
      (encPair input encLit) encBool := beq (snd input encLit).fst' (fst input encLit).fst'
  exact anyWithInput (snd encNat encRow) match_

private theorem eligible_poly (b : Bool) :
    ComputableInPolyTime (fun p : (CNF Nat × List Nat) × Nat => eligible p.1.1 b p.1.2 p.2)
      (encPair encIn encNat) encBool := by
  let input := encPair encIn encNat
  let captured := fst input encRow
  let row := snd input encRow
  have hit := touchesAt_poly.comp (captured.snd'.prod row)
  have good := (pays_poly b).comp (captured.fst'.snd'.prod row)
  exact allWithInput (fst encIn encNat).fst' (bool_or.comp ((bool_not.comp hit).prod good))

private theorem prune_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => prune p.1 b p.2) encIn encNames :=
  filterWithInput (snd encCNF encNames) (eligible_poly b)

private theorem prune_size (f : CNF Nat) (b : Bool) (allowed : List Nat) :
    (encNames (prune f b allowed)).length ≤ (encNames allowed).length :=
  length_encList_sublist encNat List.filter_sublist

theorem greatest_poly (b : Bool) :
    ComputableInPolyTime (fun f : CNF Nat => greatest f b) encCNF encNames := by
  have names := CNF.computableInPolyTime_vars encNat
  have count : ComputableInPolyTime (fun f : CNF Nat => f.vars.length) encCNF encUnary := by
    fun_prop
  have h := (iterateWith_spec (par := fun f : CNF Nat => f) id' count names (prune_poly b)
    (fun f _ s => (encNames s).length ≤ (encNames f.vars).length)
    (fun _ => le_rfl)
    (fun f _ s _ h => (prune_size f b s).trans h)
    names.polyBounded_length (fun _ _ _ _ h => h)).1
  exact h.of_enc_eq fun _ => rfl

theorem erase_poly :
    ComputableInPolyTime (fun p : CNF Nat × List Nat => erase p.2 p.1) encIn encCNF := by
  have read : ComputableInPolyTime (fun p : (CNF Nat × List Nat) × Clause Nat => (p.1.2,p.2))
      (encPair encIn encRow) encQuery := (fst encIn encRow).snd'.prod (snd encIn encRow)
  change ComputableInPolyTime _ encIn (encList encRow)
  exact filterWithInput (fst encCNF encNames) (bool_not.comp (touches_poly.comp read))

theorem step_poly (b : Bool) : ComputableInPolyTime (fun f : CNF Nat => step f b) encCNF encCNF := by
  have h := erase_poly.comp (id'.prod (greatest_poly b))
  exact h.of_enc_eq fun _ => rfl

private theorem round_poly : ComputableInPolyTime round encCNF encCNF := by
  have h := (step_poly false).comp (step_poly true)
  exact h.of_enc_eq fun _ => rfl

private theorem round_size (f : CNF Nat) : (encCNF (round f)).length ≤ (encCNF f).length :=
  length_encList_sublist encRow (round_sublist f)

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF := by
  have count : ComputableInPolyTime (fun f : CNF Nat => f.length+1) encCNF encUnary := by fun_prop
  exact (iterate_spec count id' round_poly
    (fun f _ s => (encCNF s).length ≤ (encCNF f).length) (fun _ => le_rfl)
    (fun _ _ s _ h => (round_size s).trans h)
    (size := fun f => (encCNF f).length) PolyBounded.self (fun _ _ _ _ h => h)).1

end CanonicalResidual.UniformAutarky

#print axioms CanonicalResidual.UniformAutarky.greatest_poly
#print axioms CanonicalResidual.UniformAutarky.prepare_poly
