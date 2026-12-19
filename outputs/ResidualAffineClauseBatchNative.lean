import ResidualAffineClauseBatch
import ResidualColourSignedPairProjectionNative

namespace CanonicalResidual.AffineClauseBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open PhaseJoin

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encAffineEquation N
private abbrev X := XORSAT.encoding
private abbrev S := encPair X C
private abbrev Q := encPair B X
private abbrev P := encPair B S

set_option maxHeartbeats 850000

private theorem atIndex_poly (i : Nat) : ComputableInPolyTime (fun r : Row => r.getD i (0,false)) R L := by
  simpa only [List.getD_eq_getElem?_getD] using (listGetDWithInput id' (const i) (0,false))

private theorem subsets_poly :
    ComputableInPolyTime (fun r : Row => (r.take 3).sublists) R (encList R) := by
  let x := atIndex_poly 0
  let y := atIndex_poly 1
  let z := atIndex_poly 2
  let empty : ComputableInPolyTime (fun _ : Row => ([] : Row)) R R := const []
  let stop : ComputableInPolyTime (fun _ : Row => ([] : List Row)) R (encList R) := const []
  let px := cons' x empty
  let py := cons' y empty
  let pz := cons' z empty
  let xy := cons' x py
  let xz := cons' x pz
  let yz := cons' y pz
  let xyz := cons' x yz
  let p0 := cons' empty stop
  let p1 := cons' empty (cons' px stop)
  let p2 := cons' empty (cons' px (cons' py (cons' xy stop)))
  let p3 := cons' empty (cons' px (cons' py (cons' xy (cons' pz (cons' xz (cons' yz (cons' xyz stop)))))))
  have size (i : Nat) := decide_eq' (length_list L) (const (encOut := U) i)
  apply ((size 0).ite p0 ((size 1).ite p1 ((size 2).ite p2 p3))).of_enc_eq
  rintro (_ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩) <;> rfl

private theorem candidate_poly : ComputableInPolyTime candidate R E := by
  have sum := ColourApexFold.SignedPairs.sum_bool_poly.comp (map (bool_not.comp (snd N B)))
  have names := map (fst N B)
  exact (names.prod (bool_not.comp sum)).of_enc_eq (fun _ => rfl)

theorem candidates_poly : ComputableInPolyTime candidates R X :=
  (map candidate_poly).comp (subsets_poly.comp (AutarkyProfile.dedup_poly L))

theorem requests_poly : ComputableInPolyTime requests C X :=
  (AutarkyProfile.dedup_poly E).comp
    (flatMapWithInput (f := fun (_ : CNF Nat) r => candidates r) id' (candidates_poly.comp (snd C R)))

theorem report_poly : ComputableInPolyTime (fun p : System × CNF Nat => report p.1 p.2) S Q := by
  let engine := AffineSharedElimination.run_poly
  let ans := encPair B (encList B)
  let H := encPair X ans
  have select : ComputableInPolyTime selected (encPair X (encList B)) X :=
    (map (fst E B)).comp ((filter (snd E B)).comp (zip E B))
  have emit := (snd X ans).fst'.prod (select.comp ((fst X ans).prod (snd X ans).snd'))
  let packed := (fst X C).prod (requests_poly.comp (snd X C))
  have both : ComputableInPolyTime (fun p : System × CNF Nat =>
      (requests p.2,AffineSharedElimination.run (p.1,requests p.2))) S H :=
    ((snd X X).prod engine).comp packed
  exact (emit.comp both).of_enc_eq (fun _ => rfl)

private theorem small_poly : ComputableInPolyTime small R B :=
  (unary_le' (length_list L) (const (encOut := U) 3)).comp (AutarkyProfile.dedup_poly L)

private theorem tautology_poly : ComputableInPolyTime (SignedPropagationSubstitution.tautology : Row → Bool) R B := by
  let p := fst R L
  let l := snd R L
  have other := l.fst'.prod (bool_not.comp l.snd')
  exact anyWithInput
    (test := fun (r : Row) l => r.contains (PropagationRepair.opposite l))
      id' (contains p other)

private theorem discharged_poly : ComputableInPolyTime (fun p : (System × System) × Row =>
    discharged p.1.1 p.1.2 p.2) (encPair (encPair X X) R) B := by
  let A := encPair X X
  let H := encPair A R
  let row := snd A R
  let flags := fst H E
  let e := snd H E
  have covered := anyWithInput (test := fun (p : (System × System) × Row) e => p.1.2.contains e)
    (candidates_poly.comp row) (contains flags.fst'.snd' e)
  have considered := bool_or' (tautology_poly.comp row) covered
  have slower := ConsequenceClosure.affineImplies_poly.comp ((fst A R).fst'.prod row)
  exact (small_poly.comp row).ite considered slower

private theorem trimWith_poly : ComputableInPolyTime
    (fun p : (System × CNF Nat) × System => p.1.2.filter (fun r => !discharged p.1.1 p.2 r))
    (encPair S X) C := by
  let a := fst (encPair S X) R
  let r := snd (encPair S X) R
  have keep := bool_not.comp (discharged_poly.comp ((a.fst'.fst'.prod a.snd').prod r))
  exact filterWithInput (test := fun (p : (System × CNF Nat) × System) r => !discharged p.1.1 p.2 r)
    (fst S X).snd' keep

attribute [local irreducible] report discharged in
theorem trim_poly : ComputableInPolyTime trim S C := by
  have joined : ComputableInPolyTime (fun q : System × CNF Nat => (q,(report q.1 q.2).2))
      S (encPair S X) := id'.prod report_poly.snd'
  exact trimWith_poly.comp joined

theorem body_poly : ComputableInPolyTime body C P := by
  let A := encPair S Q
  let whole := fst S Q
  let reported := snd S Q
  have trim := trimWith_poly.comp (whole.prod reported.snd')
  have assembled := reported.fst'.prod (whole.fst'.prod trim)
  have input : ComputableInPolyTime (fun f : CNF Nat => (Neighbourhood.MixedAffine.equations f,f)) C S :=
    Neighbourhood.MixedAffine.equations_poly.prod id'
  have joined : ComputableInPolyTime
      (fun q : System × CNF Nat => (q,report q.1 q.2)) S A := id'.prod report_poly
  exact (assembled.comp (joined.comp input)).of_enc_eq (fun _ => rfl)

theorem verdict_poly : ComputableInPolyTime verdict P (encOption B) := by
  have empty := (listIsEmpty' R).comp (snd B S).snd'
  exact ((bool_not.comp (fst B S)).ite (const (some false))
    (empty.ite (const (some true)) (const none))).of_enc_eq (fun _ => rfl)

theorem solve_poly : ComputableInPolyTime solve C (encOption B) := verdict_poly.comp body_poly

theorem projectedBody_poly : ComputableInPolyTime projectedBody (encPair C (encList N)) S := by
  let V := encList N
  let G := encPair S V
  have run : ComputableInPolyTime AffineAbsorption.project G S :=
    (AffineRows.project_poly.comp ((fst S V).fst'.prod AffineAbsorption.hidden_poly)).prod
      (fst S V).snd'
  have source := ((body_poly.comp (fst C V)).snd').prod (snd C V)
  exact run.comp source

end CanonicalResidual.AffineClauseBatch
