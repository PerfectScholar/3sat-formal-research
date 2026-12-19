import ResidualLinearPacketCyclePairDecision
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)

set_option maxHeartbeats 900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev NS := encList N
private abbrev B := encBool
private abbrev O := encOption B
private abbrev E := encPair N N
private abbrev ES := encList E
private abbrev G := XORSAT.encoding
private abbrev R := encEqn
private abbrev RO := encOption R
private abbrev T := encPair R RO
private abbrev TS := encList T
private abbrev TO := encOption T
private abbrev I := encPair R encUnary
private abbrev IS := encList I
private abbrev S := encPair E B
private abbrev MS := encList (encPair S S)
private abbrev KS := encList (encPair BatchBinary.encLit S)
private abbrev C := encCNF

private theorem vars_poly : ComputableInPolyTime (fun r : Eqn => r.vars) R NS :=
  encAffineEquation_vars_polyTime N id'

private theorem touches_poly : ComputableInPolyTime (fun q : IndexedRow × IndexedRow => touches q.1 q.2)
    (encPair I I) B := by
  let P := encPair I I
  let a := fst I I
  let b := snd I I
  have different := bool_not.comp (beq a.snd' b.snd')
  have shared := anyWithInput (test := fun (q : IndexedRow × IndexedRow) v => q.2.1.vars.contains v)
    (vars_poly.comp a.fst') (contains (vars_poly.comp (fst P N).snd'.fst') (snd P N))
  exact bool_and' different shared

private theorem emit_poly : ComputableInPolyTime (fun p : List IndexedRow × IndexedRow => emit p.1 p.2)
    (encPair IS I) TO := by
  let P := encPair IS I
  let Q := encPair P I
  let xs := fst IS I
  let p := snd IS I
  let q := snd P I
  let previous := (fst P I).snd'
  have partner := findWithInput (test := fun (arg : List IndexedRow × IndexedRow) q => touches arg.2 q)
    xs (touches_poly.comp (previous.prod q))
  have no := (optionSome T).comp (p.fst'.prod (const (encOut := RO) none))
  have first := binary_lt' (unary_to_binary.comp previous.snd') (unary_to_binary.comp q.snd')
  have both := (optionSome T).comp (previous.fst'.prod ((optionSome R).comp q.fst'))
  have result : ComputableInPolyTime (fun a : (List IndexedRow × IndexedRow) × IndexedRow =>
      if a.1.2.2 < a.2.2 then some (a.1.2.1,some a.2.1) else none) Q TO := by
    apply (first.ite both (const (encIn := Q) none)).of_enc_eq
    intro a
    apply congrArg TO
    simp only [Function.comp_apply,decide_eq_true_eq]
  apply (optionElimWithInput (body := fun (arg : List IndexedRow × IndexedRow) q =>
    if arg.2.2 < q.2 then some (arg.2.1,some q.1) else none) partner no result).of_enc_eq
  intro a
  unfold emit
  cases a.1.find? (touches a.2) <;> rfl

theorem blocksFor_poly : ComputableInPolyTime blocksFor G TS := by
  let all := zipIdx R
  have single : ComputableInPolyTime (Option.toList (α := Block)) TO TS := by
    let unpack := optionElimWithInput (body := fun (_ : Option Block) b => [b])
      (id' (encIn := TO)) (const (encOut := TS) []) (cons' (snd TO T) (const []))
    exact unpack.of_enc_eq (fun x => by cases x <;> rfl)
  have attempts := flatMapWithInput (f := fun (xs : List IndexedRow) p => (emit xs p).toList)
    (id' (encIn := IS)) (single.comp emit_poly)
  exact (attempts.comp all).of_enc_eq (fun rs => by rw [blocksFor,List.filterMap_eq_flatMap_toList]; rfl)

private theorem merge_poly : ComputableInPolyTime (fun p : Eqn × Eqn => merge p.1 p.2) (encPair R R) R := by
  let a := vars_poly.comp (fst R R)
  let b := vars_poly.comp (snd R R)
  let keys := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (listAppend' a b)
  exact AffineRows.plus_poly.comp (keys.prod id')

private theorem originals_poly : ComputableInPolyTime originals T G := by
  let a := fst R RO
  let o := snd R RO
  let entry := snd T R
  have tail : ComputableInPolyTime (fun b : Block => b.2.toList) T G :=
    (optionElimWithInput (body := fun (_ : Block) r => [r]) o (const []) (cons' entry (const []))).of_enc_eq
      (fun b => by cases b.2 <;> rfl)
  exact cons' a tail

private theorem tests_poly : ComputableInPolyTime tests T G := by
  let a := fst R RO
  let o := snd R RO
  let x := (fst T R).fst'
  let y := snd T R
  have plus := merge_poly.comp (x.prod y)
  let run := optionElimWithInput (body := fun (b : Block) s => [b.1,s,merge b.1 s])
    o (cons' a (const [])) (cons' x (cons' y (cons' plus (const []))))
  exact run.of_enc_eq (fun b => by unfold tests; cases b.2 <;> rfl)

private theorem combinedNames_poly : ComputableInPolyTime combinedNames TS NS := by
  have flat : ComputableInPolyTime (fun rs : Equations => rs.flatMap (·.vars)) G NS :=
    flatMapWithInput (f := fun (_ : Equations) r => r.vars) (id' (encIn := G)) (vars_poly.comp (snd G R))
  have one := (CanonicalResidual.AutarkyProfile.dedup_poly N).comp (flat.comp originals_poly)
  exact flatMapWithInput (f := fun (_ : List Block) b => (scope b).dedup)
    (id' (encIn := TS)) (one.comp (snd TS T))

theorem layoutCheck_poly :
    ComputableInPolyTime (fun p : Equations × List Block => layoutCheck p.1 p.2) (encPair G TS) B := by
  let Q := encPair G G
  let rows := fst G TS
  let blocks := snd G TS
  have material := flatMapWithInput (f := fun (_ : List Block) b => originals b)
    (id' (encIn := TS)) (originals_poly.comp (snd TS T))
  have frame := rows.prod (material.comp blocks)
  have left := allWithInput (test := fun (p : Equations × Equations) r => p.1.contains r)
    (snd G G) (contains (fst Q R).fst' (snd Q R))
  have right := allWithInput (test := fun (p : Equations × Equations) r => p.2.contains r)
    (fst G G) (contains (fst Q R).snd' (snd Q R))
  have apart := (Batch.nodup_poly N).comp (combinedNames_poly.comp blocks)
  exact bool_and' (bool_and' (left.comp frame) (right.comp frame)) apart

theorem formula_poly :
    ComputableInPolyTime (fun p : Picks × List Block =>
      ((consequences p.2).filter (fails (trueKeys p.1))).map (ban p.1)) (encPair KS TS) C := by
  have rows := flatMapWithInput (f := fun (_ : List Block) b => tests b)
    (id' (encIn := TS)) (tests_poly.comp (snd TS T))
  let P := encPair KS TS
  let Q := encPair NS G
  let ks := trueKeys_poly.comp (fst KS TS)
  have marked := filterWithInput (test := fun (p : List Nat × Equations) r => fails p.1 r) (snd NS G)
    (fails_poly.comp ((fst Q R).fst'.prod (snd Q R)))
  have bad := marked.comp (ks.prod (rows.comp (snd KS TS)))
  exact mapWithInput (f := fun (p : Picks × List Block) r => ban p.1 r) bad
    (ban_poly.comp ((fst P R).fst'.prod (snd P R)))

private theorem hornCheck_poly : ComputableInPolyTime hornCheck C B := by
  let lit := BatchBinary.encLit
  let clause := BatchBinary.encRow
  have pos := filter (snd N B)
  have count := (length_list lit).comp pos
  have acceptable := unary_le' count (const (encOut := encUnary) 1)
  exact allWithInput (test := fun (_ : CNF Nat) c => decide ((c.filter Prod.snd).length ≤ 1))
    (id' (encIn := C)) (acceptable.comp (snd C clause))

private theorem solveSelector_poly : ComputableInPolyTime solveSelector C O := by
  have dual := hornCheck_poly.comp DualHornSAT.computableInPolyTime_flip
  exact hornCheck_poly.ite ((optionSome B).comp HornSAT.computableInPolyTime_solve)
    (dual.ite ((optionSome B).comp DualHornSAT.computableInPolyTime_solve) (const none))

private theorem decideBoard_poly :
    ComputableInPolyTime (fun p : Picks × Equations => decideBoard p.1 p.2) (encPair KS G) O := by
  let ps := fst KS G
  let rs := snd KS G
  have blocks := blocksFor_poly.comp rs
  have valid := layoutCheck_poly.comp (rs.prod blocks)
  exact valid.ite (solveSelector_poly.comp (formula_poly.comp (ps.prod blocks))) (const none)

theorem attempt_poly : ComputableInPolyTime attempt MS O := by
  have es := Batch.allEdges_poly
  have valid := (Batch.nodup_poly E).comp es
  have basis := Fundamental.build_poly.comp es
  exact valid.ite (decideBoard_poly.comp (Batch.catalogue_poly.prod basis)) (const none)

attribute [local irreducible] attempt menusFor

theorem attemptThreeSAT_poly : ComputableInPolyTime attemptThreeSAT C O := by
  unfold attemptThreeSAT
  exact attempt_poly.comp menusFor_poly

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.PairBatch
