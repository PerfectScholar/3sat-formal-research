import ResidualTwoPinChoiceChainsDecode

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery (sameClauses_poly)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encCNF
private abbrev V := encList N
private abbrev P := encPair N N
private abbrev K := encPair P (encPair L (encPair L L))
private abbrev KS := encList K
private abbrev In := encPair P C
private abbrev Q := encPair C N
private abbrev S := encPair P (encPair P P)
private abbrev D := encPair (encPair C S) (encPair V (encPair V V))
private abbrev Sub := encPair C (encPair C C)
private abbrev O := encOption B

private theorem pairNames_poly : ComputableInPolyTime pairNames P V :=
  cons' (fst N N) (cons' (snd N N) (const []))

private theorem clause_poly : ComputableInPolyTime clause K R := by
  let rest := snd P (encPair L (encPair L L))
  exact cons' rest.fst' (cons' rest.snd'.fst' (cons' rest.snd'.snd' (const [])))

theorem sourceRows_poly : ComputableInPolyTime sourceRows KS C := map clause_poly

private theorem top_poly : ComputableInPolyTime (fun p : Pair × Pair => top p.1 p.2) (encPair P P) R := by
  let x := (fst P P).fst'.prod (const (encOut := B) false)
  let y := (fst P P).snd'.prod (const (encOut := B) false)
  let z := (snd P P).fst'.prod (const (encOut := B) true)
  exact cons' x (cons' y (cons' z (const [])))

private theorem middle_poly : ComputableInPolyTime middle K R := by
  let tags := fst P (encPair L (encPair L L))
  let rest := snd P (encPair L (encPair L L))
  exact cons' (tags.fst'.prod (const (encOut := B) false))
    (cons' rest.fst' (cons' (tags.snd'.prod (const (encOut := B) true)) (const [])))

private theorem bottom_poly : ComputableInPolyTime bottom K R := by
  let tags := fst P (encPair L (encPair L L))
  let rest := snd P (encPair L (encPair L L))
  exact cons' (tags.snd'.prod (const (encOut := B) false))
    (cons' rest.snd'.fst' (cons' rest.snd'.snd' (const [])))

private theorem rebuild_poly : ComputableInPolyTime
    (fun q : Pair × List Packet => rebuild q.1 q.2) (encPair P KS) C := by
  let p := (fst (encPair P KS) K).fst'
  let packet := snd (encPair P KS) K
  let a := top_poly.comp (p.prod packet.fst')
  let b := middle_poly.comp packet
  let c := bottom_poly.comp packet
  let emit := cons' a (cons' b (cons' c (const [])))
  let body := flatMapWithInput (f := fun (q : Pair × List Packet) k => gadgetRows q.1 k) (snd P KS) emit
  let control := fst P KS
  let yes := const (encIn := encPair P KS) (encOut := B) true
  let u := cons' (control.fst'.prod yes) (const [])
  let v := cons' (control.snd'.prod yes) (const [])
  exact cons' u (cons' v body)

private theorem separated_poly : ComputableInPolyTime
    (fun p : List Nat × List Nat => separated p.1 p.2) (encPair V V) B := by
  let test := contains (fst (encPair V V) N).snd' (snd (encPair V V) N)
  exact bool_not.comp (anyWithInput (test := fun p n => p.2.contains n) (fst V V) test)

theorem fresh_poly : ComputableInPolyTime (fun p : Pair × List Packet => fresh p.1 p.2)
    (encPair P KS) B := by
  let ks := snd P KS
  let hp := (map (fst P (encPair L (encPair L L))).fst').comp ks
  let tp := (map (fst P (encPair L (encPair L L))).snd').comp ks
  let ps := pairNames_poly.comp (fst P KS)
  let fixed := listAppend' ps hp
  let keep := (CNF.computableInPolyTime_vars N).comp (sourceRows_poly.comp ks)
  let first := separated_poly.comp (ps.prod hp)
  let second := separated_poly.comp (fixed.prod tp)
  let third := separated_poly.comp ((listAppend' fixed tp).prod keep)
  exact bool_and' (decide_nodup hp) (bool_and' (decide_nodup tp)
    (bool_and' first (bool_and' second third)))

private theorem topHead_poly : ComputableInPolyTime topHead (encPair P R) V := by
  let p := fst P R
  let r := snd P R
  let literal (i : Nat) := (EUThreeSAT.computableInPolyTime_literalAt i).comp r
  let pair := (literal 0).prod (literal 1)
  let off := const (encIn := encPair P R) (encOut := B) false
  let x := p.fst'.prod off
  let y := p.snd'.prod off
  let length := beq ((length_list L).comp r) (const 3)
  let inside := bool_or' (beq pair (x.prod y)) (beq pair (y.prod x))
  let seen := bool_and' length (bool_and' inside (literal 2).snd')
  exact seen.ite (cons' (literal 2).fst' (const [])) (const [])

private theorem findNegative_poly : ComputableInPolyTime findNegative Q (encOption R) := by
  let wanted := (fst Q R).snd'.prod (const (encOut := B) false)
  let first := (EUThreeSAT.computableInPolyTime_literalAt 0).comp (snd Q R)
  exact findWithInput (test := fun (p : CNF Nat × Nat) r => read r 0 == (p.2,false))
    (fst C N) (beq first wanted)

private abbrev Fields := encPair N (encPair R R)

private theorem assemblePacket_poly : ComputableInPolyTime assemblePacket Fields K := by
  let head := fst N (encPair R R)
  let one := (snd N (encPair R R)).fst'
  let two := (snd N (encPair R R)).snd'
  let field (i : Nat) := EUThreeSAT.computableInPolyTime_literalAt i
  exact (head.prod ((field 2).comp one).fst').prod
    (((field 1).comp one).prod (((field 1).comp two).prod ((field 2).comp two)))

private theorem packetAt_poly : ComputableInPolyTime packetAt Q KS := by
  let E := encPair Q R
  let ctx := fst Q R
  let one := snd Q R
  let n := ((EUThreeSAT.computableInPolyTime_literalAt 2).comp one).fst'
  let tail := findNegative_poly.comp (ctx.fst'.prod n)
  let input := fst E R
  let key := input.fst'.snd'
  let rows := input.snd'.prod (snd E R)
  let assemble := cons' (assemblePacket_poly.comp (key.prod rows)) (const [])
  let finish := optionElimWithInput (body := fun (x : (CNF Nat × Nat) × Clause Nat) last =>
    [assemblePacket (x.1.2,x.2,last)]) tail (const []) assemble
  apply (optionElimWithInput (body := fun (p : CNF Nat × Nat) first =>
    (findNegative (p.1,(read first 2).1)).elim [] (fun tail => [assemblePacket (p.2,first,tail)]))
    findNegative_poly (const []) finish).of_enc_eq
  intro p
  unfold packetAt
  cases findNegative p with
  | none => rfl
  | some first =>
      change KS (match findNegative (p.1,(read first 2).1) with
        | none => [] | some last => [assemblePacket (p.2,first,last)]) =
          KS ((findNegative (p.1,(read first 2).1)).elim [] (fun last => [assemblePacket (p.2,first,last)]))
      cases findNegative (p.1,(read first 2).1) <;> rfl

theorem readPackets_poly : ComputableInPolyTime readPackets In KS := by
  let A := encPair In R
  let p := (fst In R).fst'
  let r := snd In R
  let names := topHead_poly.comp (p.prod r)
  let row := (fst A N).fst'.snd'
  let part := packetAt_poly.comp (row.prod (snd A N))
  let fromRow := flatMapWithInput (f := fun (p : (Pair × CNF Nat) × Clause Nat) h => packetAt (p.1.2,h)) names part
  exact flatMapWithInput (f := fun (p : Pair × CNF Nat) r =>
    (topHead (p.1,r)).flatMap fun h => packetAt (p.2,h)) (snd P C) fromRow

theorem recover_poly : ComputableInPolyTime recover In (encOption C) := by
  let original := fst In KS
  let ks := snd In KS
  let pack := rebuild_poly.comp (original.fst'.prod ks)
  let equal := sameClauses_poly.comp (original.snd'.prod pack)
  let good := bool_and' (fresh_poly.comp (original.fst'.prod ks)) equal
  let accept := (optionSome C).comp (sourceRows_poly.comp ks)
  exact (good.ite accept (const none)).comp ((id' (encIn := In)).prod readPackets_poly)

theorem reduce_poly : ComputableInPolyTime reduce In C :=
  optionGetDWithInput recover_poly (snd P C)

theorem projected_poly : ComputableInPolyTime projected D Sub := by
  let prepare := ((fst (encPair C S) (encPair V (encPair V V))).snd').prod
    CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.subproblems_poly
  let s := fst S Sub
  let fs := snd S Sub
  let a := reduce_poly.comp (s.fst'.prod fs.fst')
  let b := reduce_poly.comp (s.snd'.fst'.prod fs.snd'.fst')
  let c := reduce_poly.comp (s.snd'.snd'.prod fs.snd'.snd')
  have pack : ComputableInPolyTime (fun q : Selectors × Sources =>
      (reduce (q.1.1,q.2.1),reduce (q.1.2.1,q.2.2.1),reduce (q.1.2.2,q.2.2.2)))
      (encPair S Sub) Sub := a.prod (b.prod c)
  exact (pack.comp prepare).of_enc_eq (fun d => by simp only [projected,Function.comp_apply])

theorem solve_poly : ComputableInPolyTime solve C O := by
  let ask := solveSources_poly.comp (projected_poly.comp (snd C D))
  let program := optionElimWithInput (body := fun (_ : CNF Nat) d => solveSources (projected d))
    discover_poly (const none) ask
  exact program.of_enc_eq (fun g => by unfold solve; cases discover g <;> rfl)

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains
