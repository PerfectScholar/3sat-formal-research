import ResidualParityDiscovery
import ResidualParityDeletionNative

namespace CanonicalResidual.ParityReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev encRow := BatchBinary.encRow
private abbrev encCtx := encPair encCNF encEdges
private abbrev encSeed := encPair encCtx encMark

private theorem binaryOffer_poly : ComputableInPolyTime binaryOffer encRow encEdges := by
  have first := headD (encA := encMark) (encL := encRow) (0,false)
  have second := first.comp (tail (encA := encMark) (encL := encRow))
  have two : ComputableInPolyTime (fun r : Clause Nat => r.length == 2) encRow encBool :=
    (decide_eq' (length_list encMark) (const (encOut := encUnary) 2)).of_enc_eq (fun r =>
      congrArg encBool (by by_cases h : r.length = 2 <;> simp [h]))
  have pair := first.fst'.prod (second.fst'.prod (bool_xor.comp (first.snd'.prod second.snd')))
  exact two.ite (cons' pair (const [])) (const [])

theorem evidence_poly : ComputableInPolyTime evidence encCNF encEdges := by
  exact flatMapWithInput (encIn := encCNF) (encA := encRow) (encB := encEdge)
    (f := fun _ r => binaryOffer r) id' (binaryOffer_poly.comp (snd encCNF encRow))

theorem offer_poly :
    ComputableInPolyTime (fun p : (CNF Nat × List Edge) × Mark => offer p.1 p.2)
      encSeed (encOption encCNF) := by
  let p := fst encCtx encMark
  let a := snd encCtx encMark
  have problem := p.snd'.prod (cons' a (const []))
  exact finish_poly.comp (p.fst'.prod (anchored_poly.comp problem))

theorem anchor_poly : ComputableInPolyTime anchor encCtx (encOption encMark) :=
  findWithInput ((flatten encMark).comp (fst encCNF encEdges)) (optionIsSome offer_poly)

theorem discover_poly : ComputableInPolyTime discover encCNF (encOption encCNF) := by
  have pick := optionElimWithInput (body := offer) anchor_poly (const none) offer_poly
  refine (pick.comp (id'.prod evidence_poly)).of_enc_eq ?_
  intro f
  change (encOption encCNF) ((anchor (f,evidence f)).bind (offer (f,evidence f))) =
    (encOption encCNF) ((anchor (f,evidence f)).elim none (offer (f,evidence f)))
  cases anchor (f,evidence f) <;> rfl

theorem step_poly : ComputableInPolyTime step encCNF encCNF :=
  optionGetDWithInput discover_poly id'

theorem prepare_poly : ComputableInPolyTime prepare encCNF encCNF := by
  have cap (f : CNF Nat) : (encCNF (step f)).length ≤ (encCNF f).length :=
    length_encList_sublist encRow (step_sublist f)
  exact (iterate_spec (length_list encRow) id' step_poly
    (fun f _ g => (encCNF g).length ≤ (encCNF f).length)
    (fun _ => le_rfl) (fun _ _ g _ bound => (cap g).trans bound)
    (size := fun f => (encCNF f).length) PolyBounded.self (fun _ _ _ _ h => h)).1

end CanonicalResidual.ParityReach

#print axioms CanonicalResidual.ParityReach.discover_poly
#print axioms CanonicalResidual.ParityReach.prepare_poly
