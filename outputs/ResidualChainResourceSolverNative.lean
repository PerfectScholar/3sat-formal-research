
import ResidualChainResourceSolver
import ResidualBinarySaturationSharedWitnessNative

namespace CanonicalResidual.ChainMatching.Resource

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport.ChoiceMatching (Choice Tag Lists representatives_poly)
open SemanticSupport.ChoiceMatching.Relations (Readable tags_poly verified_poly)

private abbrev B := encBool
private abbrev N := encNat
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Ns := encList N
private abbrev Ds := encList Ns
private abbrev V := encPair U L
private abbrev Vs := encList V
private abbrev Ms := encList Vs
private abbrev T := encPair V V
private abbrev Ts := encList T
private abbrev D := encPair R U
private abbrev Di := encPair D V
private abbrev P := encPair C Ts
private abbrev E := encPair N (encPair N N)
private abbrev Es := encList E
private abbrev Q := encPair Es (encPair P Vs)
private abbrev Out := encOption (encOption Ns)

set_option maxHeartbeats 2000000
attribute [local irreducible] ComputableInPolyTime

private theorem readable : Readable C compatible := by
  let x := fst (encPair C V) V
  let f := x.fst'
  let a := x.snd'.snd'.fst'
  let b := (snd (encPair C V) V).snd'.fst'
  let left := a.prod (const (encOut := B) false)
  let right := b.prod (const (encOut := B) false)
  let ab := cons' left (cons' right (const []))
  let ba := cons' right (cons' left (const []))
  let no := bool_or' (contains f ab) (contains f ba)
  exact (bool_not.comp no).of_enc_eq (fun _ => rfl)

theorem work_poly : ComputableInPolyTime work C P := by
  let toRows := (map (map ((id' (encIn := N)).prod (const (encOut := B) true)))).comp demands_poly
  let pool := ProjectionWidth.ChoicePair.options_poly.comp ((zipIdx R).comp toRows)
  let marked := (tags_poly readable).comp (id'.prod pool)
  exact (toRows.prod marked).of_enc_eq (fun _ => rfl)

theorem menus_poly : ComputableInPolyTime menus P Ms := by
  let rows := fst C Ts
  let indexed := (zipIdx R).comp rows
  exact (SemanticSupport.ChoiceMatching.lists_poly.comp ((snd C Ts).prod indexed)).of_enc_eq (fun _ => rfl)

private theorem pickIndex_poly : ComputableInPolyTime
    (fun p : List Tag × (Clause Nat × Nat) × Choice => pickIndex p.1 p.2.1 p.2.2) (encPair Ts Di) U := by
  let J := encPair Ts Di
  let indexedLits := encPair L U
  let x := fst J indexedLits
  let lit := snd J indexedLits
  let row := ((snd Ts Di).fst').fst'
  let index := x.snd'.fst'.snd'
  let seek := x.snd'.snd'
  let offer := index.prod lit.fst'
  have checked := contains x.fst' (offer.prod seek)
  let available := (zipIdx L).comp row
  have found := findWithInput
    (test := fun (p : List Tag × (Clause Nat × Nat) × Choice) (q : Literal Nat × Nat) =>
      p.1.contains ((p.2.1.2,q.1),p.2.2)) available checked
  have selection := optionMapWithInput (f := fun (_ : List Tag × (Clause Nat × Nat) × Choice) (q : Literal Nat × Nat) => q.2)
    found lit.snd'
  exact (optionGetDWithInput selection (const (encOut := U) 0)).of_enc_eq (fun _ => rfl)

theorem planNames_poly : ComputableInPolyTime
    (fun p : List Edge × Work × List Choice => planNames p.1 p.2.1 p.2.2) Q Ns := by
  let x := fst Q Di
  let item := snd Q Di
  let ticketRow := (map (fst N B)).comp item.fst'.fst'
  let known := pickIndex_poly.comp (x.snd'.fst'.snd'.prod item)
  let edges := x.fst'
  let pair := snd Es (encPair P Vs)
  let indexed := (zipIdx R).comp pair.fst'.fst'
  let zip := (ComputableInPolyTime.zip D V).comp (indexed.prod pair.snd')
  let input := edges.prod (ticketRow.prod known)
  have each := chosenNames_poly.comp input
  exact (flatMapWithInput
    (f := fun (p : List Edge × Work × List Choice) (q : (Clause Nat × Nat) × Choice) =>
      chosenNames p.1 (q.1.1.map Prod.fst) (pickIndex p.2.1.2 q.1 q.2)) zip each).of_enc_eq (fun _ => rfl)

theorem validChoices_poly : ComputableInPolyTime
    (fun p : Lists × List Choice => validChoices p.1 p.2) (encPair Ms Vs) B := by
  let G := encPair Ms Vs
  let D' := encPair V Vs
  let cs := snd Ms Vs
  let ls := fst Ms Vs
  let size := beq ((length_list V).comp cs) ((length_list Vs).comp ls)
  let unique := (AutarkyProfile.dedup_poly V).comp cs
  let noDup := beq ((length_list V).comp unique) ((length_list V).comp cs)
  let pairs := (ComputableInPolyTime.zip V Vs).comp (cs.prod ls)
  let p := snd G D'
  have offers := allWithInput (test := fun (_ : Lists × List Choice) (q : Choice × List Choice) =>
    q.2.contains q.1) pairs (contains p.snd' p.fst')
  exact (bool_and' (bool_and' size offers) noDup).of_enc_eq (fun _ => rfl)

theorem reportWith_poly : ComputableInPolyTime (fun p : CNF Nat × Work => reportWith p.1 p.2)
    (encPair C P) Out := by
  let I := encPair C P
  let J := encPair I Vs
  let input := fst I Vs
  let pick := snd I Vs
  let f := input.fst'
  let w := input.snd'
  let checked := (verified_poly readable).comp (f.prod w.snd')
  let valid := validChoices_poly.comp ((menus_poly.comp w).prod pick)
  let edges := (network_poly.comp f).fst'
  let outcome := planNames_poly.comp (edges.prod (w.prod pick))
  let ready := f.prod outcome
  let check := CanonicalResidual.LocalBinary.SharedAssembly.modelEval_poly
  let noAnswer := const (encIn := J) (encOut := Out) none
  let negative := const (encIn := J) (encOut := Out) (some none)
  let model := (optionSome (encOption Ns)).comp ((optionSome Ns).comp (snd C Ns))
  let checkModel := ((check.ite model (const (encOut := Out) none)).comp ready)
  have solve := checked.ite (valid.ite checkModel negative) noAnswer
  have labels := representatives_poly.comp (menus_poly.comp (snd C P))
  exact (solve.comp (id'.prod labels)).of_enc_eq (fun _ => rfl)

theorem report_poly : ComputableInPolyTime report C Out :=
  (reportWith_poly.comp (id'.prod work_poly)).of_enc_eq (fun _ => rfl)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  have core := report_poly.comp ChainMatching.Layout.layout_poly
  exact (optionMapWithInput (f := fun (_ : CNF Nat) (w : Option TrueNames) => w.isSome)
    core (optionIsSome (snd C (encOption Ns)))).of_enc_eq (fun _ => rfl)

#print axioms solve_poly
#print axioms report_poly

end CanonicalResidual.ChainMatching.Resource
