import ResidualAffineBoundarySyndromeGuardPathChoiceComponentsRun

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups (pinOK_poly)
open BypassRegions (reads table reads_poly table_poly)

set_option maxHeartbeats 1150000
set_option maxRecDepth 4300

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev Cs := encList C
private abbrev O := encOracle
private abbrev P := encPair O R
private abbrev OC := encPair O C
private abbrev S := encPair R N
private abbrev Ss := encList S
private abbrev OS := encPair O Ss
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev Deck := encPair OS S
private abbrev OSs := encPair O (encPair R R)
private abbrev Reply := encOption B

private theorem negate_poly : ComputableInPolyTime Propagation.flip L L :=
  ((fst N B).prod (bool_not.comp (snd N B))).of_enc_eq (fun _ => rfl)

private theorem required_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat => required p.1 p.2) P B :=
  pinOK_poly.comp ((fst O R).prod ((map negate_poly).comp (snd O R)))

private theorem available_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat => available p.1 p.2) P R := by
  let get := fst P L
  let test := pinOK_poly.comp (get.fst'.prod (cons' (snd P L) (const [])))
  exact filterWithInput (test := fun (p : Oracle × Clause Nat) l =>
    CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups.pinOK (p.1,[l])) (snd O R) test

attribute [local irreducible] ComputableInPolyTime encList encPair required available in
theorem domains_poly :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => domains p.1 p.2) OC C := by
  let scan := filterWithInput (test := fun (p : Oracle × CNF Nat) r => required p.1 r)
    (snd O C) (required_poly.comp ((fst OC R).fst'.prod (snd OC R)))
  let ready := mapWithInput (f := fun (p : Oracle × CNF Nat) r => available p.1 r) scan
    (available_poly.comp ((fst OC R).fst'.prod (snd OC R)))
  exact (AutarkyProfile.dedup_poly R).comp ready

attribute [local irreducible] ComputableInPolyTime encList encPair in
theorem clashes_poly :
    ComputableInPolyTime (fun p : Oracle × Clause Nat × Clause Nat => clashes p.1 p.2.1 p.2.2) OSs B := by
  let q := encPair OSs L
  let frame := fst q L
  have pair : ComputableInPolyTime
      (fun p : ((Oracle × Clause Nat × Clause Nat) × Literal Nat) × Literal Nat =>
        !CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups.pinOK (p.1.1.1,[p.1.2,p.2])) (encPair q L) B :=
    bool_not.comp (pinOK_poly.comp (frame.fst'.fst'.prod (cons' frame.snd' (cons' (snd q L) (const [])))))
  let anyRight := anyWithInput (test := fun (p : (Oracle × Clause Nat × Clause Nat) × Literal Nat) k =>
    !CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups.pinOK (p.1.1,[p.2,k])) (fst OSs L).snd'.snd' pair
  exact anyWithInput (test := fun (p : Oracle × Clause Nat × Clause Nat) l =>
    p.2.2.any fun k => !CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Groups.pinOK (p.1,[l,k])) (snd O (encPair R R)).fst' anyRight

attribute [local irreducible] ComputableInPolyTime encList encPair clashes in
private theorem links_poly :
    ComputableInPolyTime (fun p : (Oracle × List Slot) × Slot => links p.1.1 p.2 p.1.2) Deck Es := by
  let frame := fst Deck S
  let first := frame.snd'
  let next := snd Deck S
  let conflict := clashes_poly.comp (frame.fst'.fst'.prod (first.fst'.prod next.fst'))
  let both := cons' (first.snd'.prod next.snd') (cons' (next.snd'.prod first.snd') (const []))
  have item : ComputableInPolyTime
      (fun p : ((Oracle × List Slot) × Slot) × Slot =>
        if clashes p.1.1.1 p.1.2.1 p.2.1 then [(p.1.2.2,p.2.2),(p.2.2,p.1.2.2)] else [])
      (encPair Deck S) Es := conflict.ite both (const [])
  exact flatMapWithInput (f := fun (p : (Oracle × List Slot) × Slot) s =>
    if clashes p.1.1 p.2.1 s.1 then [(p.2.2,s.2),(s.2,p.2.2)] else []) (fst OS S).snd' item

private theorem skeleton_poly :
    ComputableInPolyTime (fun p : Oracle × List Slot => skeleton p.1 p.2) OS Es :=
  flatMapWithInput (snd O Ss) links_poly

private theorem slots_poly : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx) C Ss := by
  let recode := (fst R U).prod (unary_to_binary.comp (snd R U))
  apply ((map recode).comp (zipIdx R)).of_enc_eq
  intro f
  change Ss f.zipIdx = Ss (f.zipIdx.map (fun p : Slot => (p.1,p.2)))
  simp

attribute [local irreducible] ComputableInPolyTime encPair encList reads in
private theorem bucket_poly :
    ComputableInPolyTime (fun p : (Oracle × List Slot) × Nat => bucket p.1.1 p.1.2 p.2)
      (encPair OS N) C := by
  let ctx := fst (encPair OS N) S
  let test := reads_poly.comp (ctx.fst'.fst'.prod (ctx.snd'.prod (snd (encPair OS N) S).snd'))
  exact (map (fst R N)).comp (filterWithInput (fst OS N).snd' test)

attribute [local irreducible] ComputableInPolyTime encPair encList skeleton table bucket in
theorem plan_poly :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => plan p.1 p.2) OC Cs := by
  let input := (fst O C).prod (slots_poly.comp (snd O C))
  let ready := (table_poly.comp skeleton_poly).prod (snd O Ss)
  let part := bucket_poly.comp ((fst OS S).prod (snd OS S).snd')
  let paths := mapWithInput (f := fun (p : Oracle × List Slot) (s : Slot) => bucket p.1 p.2 s.2) (snd O Ss) part
  exact ((AutarkyProfile.dedup_poly C).comp paths).comp (ready.comp input)

theorem sizesOK_poly (cap : Nat) : ComputableInPolyTime (sizesOK cap) Cs B :=
  allWithInput (test := fun (_ : List (CNF Nat)) (g : CNF Nat) => decide (g.length ≤ cap)) id'
    (unary_le' ((length_list R).comp (snd Cs C)) (const cap))

attribute [local irreducible] ComputableInPolyTime encPair encList sizesOK BypassPairs.solveBlock in
theorem decidePlan_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Oracle × List (CNF Nat) => decidePlan cap p.1 p.2) (encPair O Cs) Reply := by
  let input := encPair O Cs
  let scan := allWithInput (test := fun (p : Oracle × List (CNF Nat)) g => BypassPairs.solveBlock cap p.1 [] g)
    (snd O Cs) ((BypassPairs.solveBlock_poly cap).comp (((fst input C).fst'.prod (const [])).prod (snd input C)))
  let ready := (sizesOK_poly cap).comp (snd O Cs)
  exact (ready.ite ((optionSome B).comp scan) (const none)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] ComputableInPolyTime encPair encList plan domains decidePlan in
theorem run_poly (cap : Nat) :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => run cap p.1 p.2) OC Reply := by
  let oracle := fst O C
  let make := plan_poly.comp (oracle.prod domains_poly)
  let finish := (decidePlan_poly cap).comp (oracle.prod make)
  exact (oracle.fst'.ite (const (some false)) finish).of_enc_eq (fun _ => rfl)

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents
