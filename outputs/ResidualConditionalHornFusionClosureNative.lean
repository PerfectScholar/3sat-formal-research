import ResidualConditionalHornFusionClosureDecision

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BinaryTorsoPath.Mixed (orElse_poly)

set_option maxRecDepth 19500
set_option maxHeartbeats 4100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev U := encUnary
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOption B
private abbrev E := encPair R R
private abbrev Es := encList E
private abbrev Q := encPair C (encPair Es C)

private theorem item_poly (i : Nat) : ComputableInPolyTime (fun r => item r i) R L :=
  listGetDWithInput id' (const (encOut := U) i) (0,false)

private theorem flip_poly : ComputableInPolyTime flip L L :=
  (fst N B).prod (bool_not.comp (snd N B))

attribute [local irreducible] item in
theorem arrangements_poly : ComputableInPolyTime arrangements R C := by
  let a := item_poly 0
  let b := item_poly 1
  let c := item_poly 2
  let triple {x y z : Row → Lit} (first : ComputableInPolyTime x R L)
      (second : ComputableInPolyTime y R L) (third : ComputableInPolyTime z R L) :=
    cons' first (cons' second (cons' third (const [])))
  let rows := cons' (triple a b c) (cons' (triple b a c) (cons' (triple a c b)
    (cons' (triple c a b) (cons' (triple b c a) (cons' (triple c b a) (const []))))))
  exact (beq (length_list L) (const 3)).ite rows (const [])

attribute [local irreducible] item flip in
private theorem pair_rule_poly : ComputableInPolyTime (fun p : Row × Row => pairRule p.1 p.2) E Es := by
  let u := fst R R
  let v := snd R R
  let first := listTakeWithInput u (const 2)
  let second := listTakeWithInput v (const 2)
  let uok := beq ((length_list L).comp u) (const 3)
  let vok := beq ((length_list L).comp v) (const 3)
  let neg := flip_poly.comp (item_poly 2)
  let whenTrue := cons' ((cons' (neg.comp u) (cons' (neg.comp v) (const []))).prod first) (const [])
  exact (bool_and' (bool_and' uok vok) (beq first second)).ite whenTrue (const [])

attribute [local irreducible] arrangements pairRule in
private theorem extract_poly : ComputableInPolyTime extract C Es := by
  have layouts : ComputableInPolyTime (fun f : Rows => f.flatMap arrangements) C C :=
    flatMapWithInput (f := fun (_ : Rows) r => arrangements r) id' (arrangements_poly.comp (snd C R))
  let context := encPair C R
  let each := pair_rule_poly.comp ((fst context R).snd'.prod (snd context R))
  have byLeft : ComputableInPolyTime (fun p : Rows × Row => p.1.flatMap (pairRule p.2)) context Es :=
    flatMapWithInput (f := fun (p : Rows × Row) v => pairRule p.2 v) (fst C R) each
  let every := flatMapWithInput (f := fun (rs : Rows) u => rs.flatMap (pairRule u)) id' byLeft
  exact (AutarkyProfile.dedup_poly E).comp (every.comp layouts)

theorem binary_poly : ComputableInPolyTime binary C C :=
  filter (unary_le' (length_list L) (const 2))

attribute [local irreducible] binary extract in
theorem prepare_poly : ComputableInPolyTime prepare C Q := by
  let seed := fst C Es
  let rules := snd C Es
  let goals := (AutarkyProfile.dedup_poly R).comp (listAppend' seed ((map (snd R R)).comp rules))
  exact ((seed.prod (rules.prod goals)).comp (binary_poly.prod extract_poly))

private theorem initial_poly : ComputableInPolyTime initial Q C :=
  filterWithInput (test := fun (p : Network) r => p.1.contains r)
    (snd C (encPair Es C)).snd' (contains (fst Q R).fst' (snd Q R))

attribute [local irreducible] keeps in
private theorem step_poly : ComputableInPolyTime (fun p : Network × Rows => step p.1 p.2)
    (encPair Q C) C := by
  let input := encPair Q C
  let filterInput := encPair input R
  let ctx := fst input R
  let hit := contains ctx.snd' (snd input R)
  let prior := fst filterInput E
  let rule := snd filterInput E
  let relevant := beq rule.snd' prior.snd'
  let enabled := contains prior.fst'.snd' rule.fst'
  let ready := anyWithInput (test := fun (p : (Network × Rows) × Row) (r : Rule) =>
    r.2 == p.2 && p.1.2.contains r.1) ctx.fst'.snd'.fst' (bool_and' relevant enabled)
  exact filterWithInput (test := fun (p : Network × Rows) r => keeps p.1 p.2 r)
    (fst Q C).snd'.snd' ((bool_or' hit ready).of_enc_eq (fun _ => by rw [keeps]))

attribute [local irreducible] step initial in
theorem close_poly : ComputableInPolyTime close Q C := by
  let book := (snd C (encPair Es C)).snd'
  let fuel := (length_list R).comp book
  have sim : ComputableInPolyTime (fun p : Network => (step p)^[p.2.2.length] (initial p)) Q C :=
    iterateWith (par := id) (step := step) id' fuel initial_poly step_poly book.polyBounded_length
      (fun p k _ => length_encList_sublist R (after_sublist p k))
  exact sim

private theorem subsumes_poly : ComputableInPolyTime (fun p : Row × Row => subsumes p.1 p.2) E B :=
  allWithInput (test := fun (p : Row × Row) l => p.2.contains l) (fst R R)
    (contains (fst E L).snd' (snd E L))

attribute [local irreducible] subsumes in
private theorem reduced_poly : ComputableInPolyTime (fun p : Rows × Rows => reduced p.1 p.2)
    (encPair C C) C := by
  let input := encPair C C
  let context := encPair input R
  let old := fst input R
  let q := snd context R
  let r := (fst context R).snd'
  let seen := anyWithInput (test := fun (p : (Rows × Rows) × Row) q => subsumes q p.2)
    old.snd' (subsumes_poly.comp (q.prod r))
  let retain := filterWithInput (test := fun (p : Rows × Rows) r => !(p.2.any (fun q => subsumes q r)))
    (fst C C) (bool_not.comp seen)
  exact listAppend' (snd C C) retain

attribute [local irreducible] reduced in
theorem finish_poly : ComputableInPolyTime (fun p : Rows × Rows => finish p.1 p.2)
    (encPair C C) O :=
  (TwoSAT.computableInPolyTime_solve.comp (snd C C)).ite
    (TwoTerminal.finishBinary_poly.comp reduced_poly) (const (some false))

attribute [local irreducible] finish close prepare in
theorem attempt_poly : ComputableInPolyTime attempt C O :=
  (computableInPolyTime_all_length_le 3).ite
    (finish_poly.comp (id'.prod (close_poly.comp prepare_poly))) (const none)

attribute [local irreducible] attempt PairedLadder.Fuse.solve in
theorem solve_poly : ComputableInPolyTime solve C O := orElse_poly attempt_poly PairedLadder.Fuse.solve_poly

#print axioms prepare_poly
#print axioms close_poly
#print axioms attempt_poly
#print axioms solve_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure
