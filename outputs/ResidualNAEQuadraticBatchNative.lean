import ResidualNAEQuadraticBatch
import ResidualNAEQuadraticQuarticNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1450000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev C := encCNF
private abbrev Ns := encCentres
private abbrev Ts := encTerms
private abbrev T := encTerm
private abbrev Ws := encList encCoupling
private abbrev W := encCoupling
private abbrev P := encPair Ns Ws

theorem spokes_poly : ComputableInPolyTime (fun p : Nat × List Coupling => spokes p.1 p.2)
    (encPair N Ws) encSpokes := by
  let J := encPair N Ws
  let v := (fst J W).fst'
  let e := snd J W
  let x := e.fst'.fst'
  let y := e.fst'.snd'
  let apart := bool_not.comp (beq x y)
  let hit := bool_and' apart (bool_or' (beq x v) (beq y v))
  let otherCode := (beq x v).ite y x
  have incident := filterWithInput (test := fun (p : Nat × List Coupling) e => touches p.1 e) (snd N Ws) hit
  exact mapWithInput (f := fun (p : Nat × List Coupling) e => (other p.1 e,e.2))
    incident (otherCode.prod e.snd')

private theorem independent_poly : ComputableInPolyTime (fun p : Input => independent p.1 p.2) P B := by
  let cs := (fst P W).fst'
  let e := snd P W
  let x := e.fst'.fst'
  let y := e.fst'.snd'
  have test := bool_or' (beq x y) (bool_not.comp (bool_and' (contains cs x) (contains cs y)))
  exact allWithInput (test := fun (p : Input) (e : Coupling) =>
    e.1.1 == e.1.2 || !(p.1.contains e.1.1 && p.1.contains e.1.2)) (snd Ns Ws) test

private theorem exterior_poly : ComputableInPolyTime (fun p : Input => exterior p.1 p.2) P Ws := by
  let cs := (fst P W).fst'
  let e := snd P W
  let x := e.fst'.fst'
  let y := e.fst'.snd'
  have found := bool_and' (bool_not.comp (beq x y)) (bool_or' (contains cs x) (contains cs y))
  exact filterWithInput (test := fun (p : Input) (e : Coupling) => !(hasCentre p.1 e))
    (snd Ns Ws) (bool_not.comp found)

theorem eligible_poly : ComputableInPolyTime eligible encSpokes B := by
  let len := length_list encSpoke
  let le4 := unary_le.comp (len.prod (const 4))
  let not4 := bool_not.comp (beq len (const 4))
  let unique := decide_nodup (names_poly.comp atFour_poly)
  exact bool_and' le4 (bool_or' not4 unique)

private theorem localTerms_poly : ComputableInPolyTime localTerms encSpokes Ts :=
  emit_poly.comp (atFour_poly.prod (beq (length_list encSpoke) (const 4)))

private theorem baseTerms_poly : ComputableInPolyTime baseTerms Ws Ts := by
  let pair := edgeSupport_poly.comp (fst encKey I)
  let scaled := intBin_mul' (const 8) (snd encKey I)
  exact map (pair.prod scaled)

private theorem negateTerms_poly : ComputableInPolyTime negateTerms Ts Ts :=
  map ((fst Ns I).prod (intBin_neg.comp (snd Ns I)))

private theorem lookup : ComputableInPolyTime (fun p : Input × Nat => spokes p.2 p.1.2) (encPair P N) encSpokes :=
  spokes_poly.comp ((snd P N).prod (fst P N).snd')

theorem polynomial_poly : ComputableInPolyTime polynomial P Ts := by
  have terms : ComputableInPolyTime (fun p : Input × Nat => negateTerms (localTerms (spokes p.2 p.1.2)))
      (encPair P N) Ts :=
    negateTerms_poly.comp (localTerms_poly.comp lookup)
  have scan := flatMapWithInput (f := fun (x : Input) (v : Nat) => negateTerms (localTerms (spokes v x.2)))
    (fst Ns Ws) terms
  exact listAppend' (baseTerms_poly.comp exterior_poly) scan

private theorem checkedInput_poly : ComputableInPolyTime checkedInput P B := by
  have candidates := allWithInput (test := fun (p : Input) v => eligible (spokes v p.2))
    (fst Ns Ws) (eligible_poly.comp lookup)
  exact bool_and' (bool_and' (decide_nodup (fst Ns Ws)) independent_poly) candidates

theorem weightAt_poly : ComputableInPolyTime (fun p : Terms × Support => weightAt p.1 p.2)
    (encPair Ts Ns) I := by
  let J := encPair Ts Ns
  let e := snd J T
  let s := (fst J T).snd'
  have selected := filterWithInput (test := fun (p : Terms × Support) r => r.1 == p.2)
    (fst Ts Ns) (beq e.fst' s)
  exact intBin_sum.comp ((map (snd Ns I)).comp selected)

theorem aggregate_poly : ComputableInPolyTime aggregate Ts Ts := by
  let keys := map (fst Ns I)
  let K := encPair Ts Ns
  have unique := eraseDupsByWithInput (r := fun (_ : Terms) (x y : Support) => x == y) keys
    (beq (fst K Ns).snd' (snd K Ns))
  have rows := mapWithInput (f := fun (ts : Terms) (s : Support) => (s,weightAt ts s))
    unique ((snd Ts Ns).prod weightAt_poly)
  have nonzero : ComputableInPolyTime (fun t : Term => t.2 != 0) T B :=
    bool_not.comp (beq (snd Ns I) (const 0))
  exact (filter nonzero).comp rows

private theorem pairwiseOnly_poly : ComputableInPolyTime pairwiseOnly Ts B := by
  let nameCount := (length_list N).comp (snd Ts T).fst'
  let test := unary_le.comp (nameCount.prod (const 2))
  exact allWithInput (test := fun (_ : Terms) (t : Term) => decide (t.1.length ≤ 2))
    (id' (encIn := Ts)) test

theorem batchReduce_poly : ComputableInPolyTime batchReduce P (encOption Ts) := by
  let data := aggregate_poly.comp polynomial_poly
  let choose := pairwiseOnly_poly.ite (optionSome Ts) (const none)
  exact checkedInput_poly.ite (choose.comp data) (const none)

theorem rawBatch_poly : ComputableInPolyTime (fun p : CNF Nat × Centres => rawBatch p.1 p.2)
    (encPair C Ns) (encOption (encPair I Ts)) := by
  let J := encPair C Ns
  let K := encPair J encEnergy
  let sub := fst J encEnergy
  let e := snd J encEnergy
  let projected := batchReduce_poly.comp (sub.snd'.prod e.snd')
  let clip := fst K Ts
  let target := intBin_mul' (const 8) clip.snd'.fst'
  have mapped := optionMapWithInput (f := fun (p : (CNF Nat × Centres) × Energy) (ts : Terms) => (8*p.2.1,ts))
    projected (target.prod (snd K Ts))
  have stages := optionElimWithInput (body := fun (p : CNF Nat × Centres) (e : Energy) =>
    (batchReduce (p.2,e.2)).map fun ts => (8*e.1,ts)) (compile_poly.comp (fst C Ns)) (const none) mapped
  apply stages.of_enc_eq
  intro p
  cases h : compile p.1 with
  | none => simp [rawBatch,h]
  | some e =>
    simp [rawBatch,h]
    cases batchReduce (p.2,e.2) <;> rfl

#print axioms polynomial_poly
#print axioms aggregate_poly
#print axioms batchReduce_poly
#print axioms rawBatch_poly

end CanonicalResidual.NAE.QuadraticStar.Batch
