import ResidualPhaseCommonQuotient
import ResidualPhaseComponentWidthNative

namespace CanonicalResidual.ProjectionWidth.CommonQuotient

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Unate (Phases)

private abbrev F := Unate.encPhases
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encPair encNat L
private abbrev S := encList E
private abbrev Q := encPair F encNat
private abbrev C := encPair S F

set_option maxHeartbeats 900000

private theorem rows_poly :
    ComputableInPolyTime (fun e : Nat × (Nat × Bool) => rows e.1 e.2.1 e.2.2) E encCNF := by
  let u := fst encNat L
  let v := (snd encNat L).fst'
  let b := (snd encNat L).snd'
  have first := cons' (u.prod (const false)) (cons' (v.prod (bool_not.comp b)) (const []))
  have second := cons' (u.prod (const true)) (cons' (v.prod b) (const []))
  exact cons' first (cons' second (const []))

private theorem key_poly :
    ComputableInPolyTime (fun q : Phases × (Nat × (Nat × Bool)) => key q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair F E) encBool := by
  let p := fst F E
  let r := rows_poly.comp (snd F E)
  have body : ComputableInPolyTime (fun q : Phases × (CNF Nat) =>
      JointPivot.implies (q.1.1,q.2) && JointPivot.implies (q.1.2,q.2))
      (encPair F encCNF) encBool :=
    bool_and' (JointPivot.implies_poly.comp ((fst F encCNF).fst'.prod (snd F encCNF)))
      (JointPivot.implies_poly.comp ((fst F encCNF).snd'.prod (snd F encCNF)))
  exact body.comp (p.prod r)

private theorem related_poly :
    ComputableInPolyTime (fun q : (Phases × Nat) × Nat => related q.1.1 q.1.2 q.2)
      (encPair Q encNat) encBool := by
  let q := fst Q encNat
  let v := snd Q encNat
  have query (b : Bool) := key_poly.comp (q.fst'.prod (q.snd'.prod (v.prod (const b))))
  exact bool_or' (query false) (query true)

theorem active_poly : ComputableInPolyTime active F (encList encNat) :=
  (CNF.computableInPolyTime_distinctVars encNat).comp Component.union_poly

theorem representative_poly :
    ComputableInPolyTime (fun q : Phases × Nat => representative q.1 q.2) Q encNat :=
  optionGetDWithInput (findWithInput (active_poly.comp (fst F encNat)) related_poly) (snd F encNat)

private theorem choose_poly :
    ComputableInPolyTime (fun q : Phases × Nat => choose q.1 q.2) Q L := by
  let q := fst Q encNat
  let v := snd Q encNat
  have sign := bool_not.comp (key_poly.comp (q.fst'.prod (q.snd'.prod (v.prod (const false)))))
  have body : ComputableInPolyTime (fun q : (Phases × Nat) × Nat => (q.2,!key q.1.1 q.1.2 q.2 false))
      (encPair Q encNat) L := v.prod sign
  have input : ComputableInPolyTime (fun q : Phases × Nat => (q,representative q.1 q.2))
      Q (encPair Q encNat) := id'.prod representative_poly
  exact (body.comp input).of_enc_eq (fun _ => rfl)

theorem plan_poly : ComputableInPolyTime plan F S :=
  mapWithInput (f := fun p u => (u,choose p u)) active_poly ((snd F encNat).prod choose_poly)

private theorem lookup_poly :
    ComputableInPolyTime (fun q : Plan × Nat => lookup q.1 q.2) (encPair S encNat) L := by
  let input := encPair S encNat
  let u := snd S encNat
  have found := findWithInput (test := fun (q : Plan × Nat) (e : Nat × (Nat × Bool)) => e.1 == q.2) (fst S encNat)
    (beq (snd input E).fst' (fst input E).snd')
  have tag := optionMapWithInput (f := fun _ (e : Nat × (Nat × Bool)) => e.2) found ((snd input E).snd')
  exact optionGetDWithInput tag (u.prod (const false))

private theorem rename_poly :
    ComputableInPolyTime (fun q : Plan × Literal Nat => SignedPropagationSubstitution.rename (lookup q.1) q.2)
      (encPair S L) L := by
  let lit := snd S L
  have tag := lookup_poly.comp ((fst S L).prod lit.fst')
  exact (tag.fst'.prod (tag.snd'.ite (bool_not.comp lit.snd') lit.snd')).of_enc_eq
    (by intro q; simp [SignedPropagationSubstitution.rename,SignedPropagationSubstitution.signedValue])

private theorem mapped_poly :
    ComputableInPolyTime (fun q : Plan × CNF Nat => mapped (lookup q.1) q.2)
      (encPair S encCNF) encCNF := by
  have row := mapWith rename_poly (fst S R) (snd S R)
  exact mapWith row (fst S encCNF) (snd S encCNF)

private theorem reduceWith_poly :
    ComputableInPolyTime (fun q : Plan × Phases => reduceWith q.1 q.2) C F := by
  let s := fst S F
  let p := snd S F
  exact (mapped_poly.comp (s.prod p.fst')).prod (mapped_poly.comp (s.prod p.snd'))

theorem reduce_poly : ComputableInPolyTime reduce F F := by
  have input : ComputableInPolyTime (fun p : Phases => (plan p,p)) F C := plan_poly.prod id'
  exact (reduceWith_poly.comp input).of_enc_eq (fun _ => rfl)

private theorem links_poly : ComputableInPolyTime links S encCNF :=
  flatMapWithInput id' (rows_poly.comp (snd S E))

private theorem binary_poly : ComputableInPolyTime Mixed.binary F encBool := by
  let small := computableInPolyTime_all_length_le 2
  exact bool_and' (small.comp (fst encCNF encCNF)) (small.comp (snd encCNF encCNF))

theorem recognize_poly (k : Nat) : ComputableInPolyTime (recognize k) F (encOption encBool) :=
  binary_poly.ite ((Component.recognize_poly k).comp reduce_poly) (const none)

private theorem summarizeWith_poly (k : Nat) :
    ComputableInPolyTime (summarizeWith k) C (encOption encCNF) := by
  have reduced := (Component.summarize_poly k).comp reduceWith_poly
  have add := listAppend' (links_poly.comp (fst C encCNF).fst') (snd C encCNF)
  exact optionMapWithInput reduced add

theorem summarize_poly (k : Nat) : ComputableInPolyTime (summarize k) F (encOption encCNF) := by
  have input : ComputableInPolyTime (fun p : Phases => (plan p,p)) F C := plan_poly.prod id'
  exact binary_poly.ite ((summarizeWith_poly k).comp input) (const none)

end CanonicalResidual.ProjectionWidth.CommonQuotient

#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.plan_poly
#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.recognize_poly
#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.summarize_poly
