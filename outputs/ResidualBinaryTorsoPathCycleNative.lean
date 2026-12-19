import ResidualBinaryTorsoPathCycle

namespace CanonicalResidual.BinaryTorsoPath.Cycle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev encCut := encPair (encList encNat) encNat
private abbrev C := encCNF
private abbrev K := encList encNat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev U := encPair encCut encNat
private abbrev W := encPair C encCut
private abbrev E := encPair encNat encNat
private abbrev B := encPair C E
private abbrev O := encOption encBool

set_option maxHeartbeats 1400000

theorem fresh_poly : ComputableInPolyTime fresh C encNat :=
  binary_add' (binary_sum.comp (CNF.computableInPolyTime_vars encNat)) (const 1)

private theorem select_poly :
    ComputableInPolyTime (fun q : Discovery.Key × Clause Nat => selected q.1 q.2)
      (encPair K R) encBool :=
  allWithInput (test := fun (q : Discovery.Key × Clause Nat) (l : Literal Nat) => q.1.contains l.1)
    (snd K R) (contains (fst (encPair K R) L).fst' (snd (encPair K R) L).fst')

private theorem splitRow_poly :
    ComputableInPolyTime (fun q : (Cut × Nat) × Clause Nat => splitRow q.1.1 q.1.2 q.2)
      (encPair U R) R := by
  let args := fst U R
  let r := snd U R
  let u := fst (encPair U R) L
  let l := snd (encPair U R) L
  let name := (beq l.fst' u.fst'.fst'.snd').ite u.fst'.snd' l.fst'
  have move : ComputableInPolyTime (fun q : (Cut × Nat) × Clause Nat =>
      q.2.relabel (copyName q.1.1.2 q.1.2)) (encPair U R) R :=
    mapWithInput (f := fun (q : (Cut × Nat) × Clause Nat) (l : Literal Nat) =>
      (copyName q.1.1.2 q.1.2 l.1,l.2))
      r (name.prod l.snd')
  exact (select_poly.comp (args.fst'.fst'.prod r)).ite move r

theorem splitRows_poly :
    ComputableInPolyTime (fun q : CNF Nat × Cut => splitRows q.1 q.2) W C := by
  let p := fst W R
  let copy := fresh_poly.comp p.fst'
  exact mapWithInput (f := fun (q : CNF Nat × Cut) r => splitRow q.2 (fresh q.1) r)
    (fst C encCut) (splitRow_poly.comp ((p.snd'.prod copy).prod (snd W R)))

theorem plan_poly :
    ComputableInPolyTime (fun q : CNF Nat × Nat × Nat => plan q.1 q.2.1 q.2.2) B encPlan := by
  let f := fst C E
  let ports := snd C E
  have step := Discovery.trace_poly.comp ((Discovery.rawKeys_poly.comp f).prod ports)
  have bag := Discovery.attach_poly.comp ((fst B encTriple).fst'.prod (snd B encTriple))
  have bags := mapWithInput (f := fun (q : CNF Nat × Nat × Nat) t => Discovery.attach q.1 t) step bag
  exact ports.fst'.prod (ports.snd'.prod bags)

theorem covered_poly :
    ComputableInPolyTime (fun q : CNF Nat × Plan => covered q.1 q.2) encInput encBool := by
  let f := fst C encPlan
  let p := snd C encPlan
  let built := formula_poly.comp p.snd'.snd'
  exact bool_and' (bool_and' (check_poly.comp p) (inside_poly.comp (f.prod built)))
    (inside_poly.comp (built.prod f))

private theorem diagonal_poly : ComputableInPolyTime diagonal encTable encBool :=
  bool_or' (fst (encPair encBool encBool) (encPair encBool encBool)).fst'
    (snd (encPair encBool encBool) (encPair encBool encBool)).snd'

attribute [local irreducible] plan covered summary ComputableInPolyTime encPair encList in
theorem tryCut_poly :
    ComputableInPolyTime (fun q : CNF Nat × Cut => tryCut q.1 q.2) W O := by
  let g := splitRows_poly
  let fresh := fresh_poly.comp (fst C encCut)
  have p := plan_poly.comp (g.prod ((snd C encCut).snd'.prod fresh))
  have valid := covered_poly.comp (g.prod p)
  have table := summary_poly.comp p.snd'.snd'
  exact valid.ite ((optionSome encBool).comp (diagonal_poly.comp table)) (const none)

theorem cuts_poly : ComputableInPolyTime cuts C (encList encCut) := by
  have inside : ComputableInPolyTime (fun q : CNF Nat × Discovery.Key => q.2.map (fun v => (q.2,v)))
      (encPair C K) (encList encCut) :=
    mapWithInput (f := fun q v => (q.2,v)) (snd C K)
      ((fst (encPair C K) encNat).snd'.prod (snd (encPair C K) encNat))
  exact flatMapWithInput (f := fun (_ : CNF Nat) k => k.map (fun v => (k,v))) Discovery.rawKeys_poly inside

private theorem find_bind {A B : Type} (xs : List A) (f : A → Option B) :
    (xs.find? (fun a => (f a).isSome)).bind f = xs.findSome? f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x with
    | none => simpa [List.find?_cons,List.findSome?_cons,h] using ih
    | some y => simp [h]

theorem attempt_poly : ComputableInPolyTime attempt C O := by
  have first := findWithInput (test := fun f c => (tryCut f c).isSome) cuts_poly (optionIsSome tryCut_poly)
  have answer := optionElimWithInput (body := tryCut) first (const none) tryCut_poly
  apply answer.of_enc_eq
  intro f
  rw [attempt,← find_bind]
  cases ((cuts f).find? (fun c => (tryCut f c).isSome)) <;> rfl

end CanonicalResidual.BinaryTorsoPath.Cycle
