
import ResidualBinarySaturationRelationalPorts
import ResidualSemanticSupportForcedFloodDetachNative
import ResidualChainMatchingLayoutNative
import ResidualBinaryBankTernaryTripleNative

namespace CanonicalResidual.LocalBinary.RelationalPorts

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport.ForcedFlood.Detach (learned learned_poly)
open ChainMatching.Layout (sameLits_poly)
open BoundedInputResolution (opposite)
open CanonicalResidual.BinaryBankHull.LearnedFrame.TernaryTriples (filterMapWith)

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev X := encPair C (encPair Ns C)
private abbrev I := encPair C N
private abbrev J := encPair I R
private abbrev H := encPair Ns N
private abbrev K := encPair H R
private abbrev S := encPair (encPair Ns C) N
private abbrev T := encPair S R
private abbrev Y := encPair X R
private abbrev O := encOption L
private abbrev Os := encList O

private theorem freePositive_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => freePositive p.1 p.2) I B := by
  let x := fst I R
  let r := snd I R
  exact bool_not.comp (anyWithInput
    (test := fun (p : CNF Nat × Nat) r => r.contains (p.2,false))
    (fst C N) (contains r (x.snd'.prod (const false))))

private theorem marksAt_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Nat) × Clause Nat => marksAt p.1.1 p.1.2 p.2) J B := by
  let x := fst J L
  let l := snd J L
  let r := snd I R
  have pos := allWithInput
    (test := fun (_ : (CNF Nat × Nat) × Clause Nat) (l : Lit) => l.2) r l.snd'
  have others := allWithInput
    (test := fun (p : (CNF Nat × Nat) × Clause Nat) (l : Lit) =>
      l.1 == p.1.2 || freePositive p.1.1 l.1) r
    (bool_or' (beq l.fst' x.fst'.snd') (freePositive_poly.comp (x.fst'.fst'.prod l.fst')))
  exact bool_and' (bool_and' pos (contains r ((fst I R).snd'.prod (const true)))) others

private theorem marked_poly : ComputableInPolyTime (fun p : CNF Nat × Nat => marked p.1 p.2) I B :=
  anyWithInput (test := fun (p : CNF Nat × Nat) r => marksAt p.1 p.2 r) (fst C N) marksAt_poly

theorem marks_poly : ComputableInPolyTime marks C Ns :=
  filterWithInput (CNF.computableInPolyTime_distinctVars N) marked_poly

private theorem readRole_poly (port : Bool) :
    ComputableInPolyTime (fun p : (List Nat × Nat) × Clause Nat => readRole p.1.1 p.1.2 port p.2) K O := by
  let h := fst K L
  let l := snd K L
  exact findWithInput
    (test := fun (p : (List Nat × Nat) × Clause Nat) (l : Lit) =>
      l.1 != p.1.2 && (p.1.1.contains l.1 == port)) (snd H R)
    (bool_and' (bool_not.comp (beq l.fst' h.fst'.snd'))
      (beq (contains h.fst'.fst' l.fst') (const port)))

private theorem select_poly :
    ComputableInPolyTime (fun p : ((List Nat × CNF Nat) × Nat) × Clause Nat =>
      select p.1.1.1 p.1.1.2 p.1.2 p.2) T O := by
  let x := fst S R
  let r := snd S R
  let request := (x.fst'.fst'.prod x.snd').prod r
  let a := optionGetDWithInput ((readRole_poly false).comp request) (const (0,false))
  let p := optionGetDWithInput ((readRole_poly true).comp request) (const (0,false))
  let row := cons' (x.snd'.prod (const false)) (cons' a (cons' p (const [])))
  have opp : ComputableInPolyTime opposite L L := (fst N B).prod (bool_not.comp (snd N B))
  exact (bool_and' (sameLits_poly.comp (r.prod row))
    (contains x.fst'.snd' (cons' (opp.comp p) (const [])))).ite ((optionSome L).comp a) (const none)

theorem follow_poly : ComputableInPolyTime (fun p : Context × Nat => follow p.1 p.2)
    (encPair X N) O := by
  let h := encPair X N
  let x := fst h R
  let r := snd h R
  have possible := filterMapWith
    (model := fun (p : Context × Nat) row => select p.1.2.1 p.1.2.2 p.2 row)
    ((fst X N).fst') (select_poly.comp ((x.fst'.snd'.prod x.snd').prod r))
  have h := (findWithInput (test := fun (_ : Clause Nat) (_ : Lit) => true) id' (const true)).comp possible
  convert h using 1
  funext p
  simp only [follow,Function.comp_apply]
  cases p.1.1.filterMap (select p.1.2.1 p.1.2.2 p.2) <;> rfl

private theorem projectRow_poly :
    ComputableInPolyTime (fun p : Context × Clause Nat => projectRow p.1 p.2) Y (encOption R) := by
  let r := snd X R
  let x := fst Y L
  let l := snd Y L
  let ios := mapWithInput (f := fun (p : Context × Clause Nat) (l : Lit) => follow p.1 l.1)
    r (follow_poly.comp (x.fst'.prod l.fst'))
  have clean := allWithInput (test := fun (p : Context × Clause Nat) (l : Lit) =>
    l.2 && !p.1.2.1.contains l.1) r
    (bool_and' l.snd' (bool_not.comp (contains x.fst'.snd'.fst' l.fst')))
  have ready := allWithInput (test := fun (_ : List (Option Lit)) (o : Option Lit) => o.isSome)
    id' (optionIsSome (snd Os O))
  have read := filterMapWith (model := fun (_ : List (Option Lit)) (o : Option Lit) => o)
    id' (snd Os O)
  exact (bool_and' clean (ready.comp ios)).ite ((optionSome R).comp (read.comp ios)) (const none)

theorem projectContext_poly : ComputableInPolyTime
    (fun p : Context => p.1.filterMap (projectRow p)) X C :=
  filterMapWith (model := fun (x : Context) r => projectRow x r)
    (fst C (encPair Ns C)) projectRow_poly

theorem projectWith_poly (k : Nat) :
    ComputableInPolyTime (fun p : CNF Nat × List Nat =>
      p.1.filterMap (projectRow (p.1,p.2,learned k p.1))) (encPair C Ns) C := by
  let f := fst C Ns
  have machine := projectContext_poly.comp (f.prod ((snd C Ns).prod ((learned_poly k).comp f)))
  exact machine.of_enc_eq (fun _ => rfl)

theorem prepare_poly (k : Nat) : ComputableInPolyTime (prepare k) C C :=
  ((projectWith_poly k).comp (id'.prod marks_poly)).of_enc_eq (fun _ => rfl)

#print axioms follow_poly
#print axioms projectContext_poly
#print axioms projectWith_poly
#print axioms prepare_poly

end CanonicalResidual.LocalBinary.RelationalPorts
