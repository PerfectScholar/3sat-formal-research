import ResidualNAEQuadraticCliqueSymmetricPairUniformFrontierStorage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 440000
set_option maxRecDepth 17000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev K := encKey
private abbrev Ks := encKeys
private abbrev Gs := encLayer
private abbrev Ws := encList encCoupling
private abbrev O := encOption Ks
private abbrev R := encPair Ks O
private abbrev Rs := encList R
private abbrev D := encPair Ws Ks
private abbrev F := encFrontier
private abbrev V := encPair U D
private abbrev Q := encPair V F
private abbrev X := List Coupling × List Key
private abbrev Context := Nat × X

theorem remain_poly : ComputableInPolyTime (fun p : List Key × List Key => remain p.1 p.2)
    (encPair Ks Ks) Ks := by
  let q := fst (encPair Ks Ks) K
  let r := snd (encPair Ks Ks) K
  exact filterWithInput (test := fun (p : List Key × List Key) r => !(p.2.contains r))
    (fst Ks Ks) (bool_not.comp (contains q.snd' r))

private theorem extend_poly : ComputableInPolyTime (fun p : (List Key × List Key) × Key => extend p.1.1 p.1.2 p.2)
    (encPair (encPair Ks Ks) K) Ks := by
  let C := encPair (encPair Ks Ks) K
  let q := fst C K
  let r := snd C K
  let test := bool_or' (beq r q.snd') (contains q.fst'.snd' r)
  exact filterWithInput (test := fun (p : (List Key × List Key) × Key) r => (r == p.2) || p.1.2.contains r)
    (fst (encPair Ks Ks) K).fst' test

private theorem review_poly : ComputableInPolyTime (fun p : X × Layer => review p.1.1 p.1.2 p.2)
    (encPair D Gs) Rs := by
  let P := encPair D Gs
  let input := (fst P Ks).fst'
  let ds := snd P Ks
  let ps := remain_poly.comp (input.snd'.prod ds)
  let test := ExceptionSet.obstruction_poly.comp (input.fst'.prod ps)
  exact mapWithInput (f := fun (p : X × Layer) ds => (ds,obstruction p.1.1 (remain p.1.2 ds)))
    (snd D Gs) (ds.prod test)

private theorem missing_poly : ComputableInPolyTime (fun o : Option (List Key) => o.isNone) O B := by
  have b := optionElimWithInput (body := fun (_ : Option (List Key)) (_ : List Key) => false)
    (id' (encIn := O)) (const (encOut := B) true) (const false)
  exact b.of_enc_eq (fun o => by cases o <;> rfl)

private theorem found_poly : ComputableInPolyTime found Rs O := by
  let row := snd Rs R
  let a := findWithInput (test := fun (_ : List Review) r => r.2.isNone)
    (id' (encIn := Rs)) (missing_poly.comp row.snd')
  exact optionMapWithInput (f := fun (_ : List Review) r => r.1) a (snd Rs R).fst'

private theorem grow_poly : ComputableInPolyTime (fun p : List Key × List Review => grow p.1 p.2)
    (encPair Ks Rs) Gs := by
  let P := encPair Ks Rs
  let C := encPair P R
  let keys := snd C Ks
  let job := fst (encPair C Ks) K
  let x := snd (encPair C Ks) K
  let maker := extend_poly.comp ((job.fst'.fst'.fst'.prod job.fst'.snd'.fst').prod x)
  have build := mapWithInput (f := fun (p : ((List Key × List Review) × Review) × List Key) q =>
    extend p.1.1.1 p.1.2.1 q) keys maker
  have growRow := optionElimWithInput (body := fun (p : (List Key × List Review) × Review) b =>
    b.map (extend p.1.1 p.2.1)) (snd P R).snd' (const (encOut := Gs) []) build
  have all := flatMapWithInput (f := fun (p : List Key × List Review) r =>
    r.2.elim [] (fun b => b.map (extend p.1 r.1))) (snd Ks Rs) growRow
  let l := (fst (encPair P Ks) Ks).snd'
  let r := snd (encPair P Ks) Ks
  exact eraseDupsByWithInput (r := fun (_ : List Key × List Review) p q => p == q) all (beq l r)

private theorem checked_poly : ComputableInPolyTime
    (fun p : (Nat × List Key) × List Review =>
      (found p.2).elim (none,keep p.1.1 (grow p.1.2 p.2)) (fun pins => (some pins,[])))
    (encPair (encPair U Ks) Rs) F := by
  let T := encPair U Ks
  let M := encPair T Rs
  let args := fst T Rs
  let rs := snd T Rs
  let hit := found_poly.comp rs
  let children := grow_poly.comp (args.snd'.prod rs)
  let width := (length_list Ks).comp children
  let kept := ite_decide (unary_le' width args.fst') children (const (encOut := Gs) [])
  let next := (const (encOut := O) none).prod kept
  let stop := ((optionSome Ks).comp (snd M Ks)).prod (const (encOut := Gs) [])
  exact optionElimWithInput (body := fun (_ : (Nat × List Key) × List Review) pins => (some pins,[]))
    hit next stop

theorem advance_poly : ComputableInPolyTime (fun q : Context × Frontier => advance q.1.1 q.1.2.1 q.1.2.2 q.2)
    Q F := by
  let cfg := fst V F
  let s := snd V F
  let rs := review_poly.comp (cfg.snd'.prod s.snd')
  let prepare := (cfg.fst'.prod cfg.snd'.snd').prod rs
  let proceed := checked_poly.comp prepare
  let hasNoAnswer := missing_poly.comp s.fst'
  refine (hasNoAnswer.ite proceed s).of_enc_eq ?_
  intro p
  cases h : p.2.1 <;> simp [advance,h]

theorem explore_poly : ComputableInPolyTime (fun p : Context => explore p.1 p.2.1 p.2.2) V F := by
  let n : PolyBounded (fun p : Context => (V p).length) (fun p => (V p).length) := PolyBounded.self
  let span (m : Context → Nat) (b : PolyBounded (fun p : Context => (V p).length) m) :=
    ((PolyBounded.const 2).mul b).add (.const 1)
  let row := n.mul (span _ n)
  let queued := n.mul (span _ row)
  have storage : PolyBounded (fun p : Context => (V p).length) (fun p => frontierCap (V p).length) :=
    (span _ (row.add (.const 1))).add queued
  let steps := unary_add' ((length_list K).comp (snd U D).snd') (const 1)
  refine iterateWith (par := id) (step := fun (p : Context) s => advance p.1 p.2.1 p.2.2 s)
    id' steps (const start) advance_poly storage ?_
  intro p i _
  have cap : p.1 ≤ (V p).length := by
    simpa only [encUnary_apply,List.length_replicate] using length_le_encPair_left U D p
  have positive : 1 ≤ (V p).length := by rw [length_encPair]; omega
  exact frontier_storage p.1 p.2.1 p.2.2 i _ cap positive
    ((length_le_encPair_right Ws Ks p.2).trans (length_le_encPair_right U D p))

#print axioms review_poly
#print axioms advance_poly
#print axioms explore_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint.Uniform
