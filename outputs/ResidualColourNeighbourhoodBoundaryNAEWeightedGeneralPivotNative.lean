import ResidualColourNeighbourhoodBoundaryNAEWeightedGeneralPivot

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev O := encOption B
private abbrev C := encPair R O
private abbrev Cs := encList C
private abbrev P := encPair I I
private abbrev D := encPair R P
private abbrev Ds := encList D
private abbrev X := encPair W Ds
private abbrev Y := encPair X C
private abbrev Z := encPair Y D
private abbrev A := encPair L Ws
private abbrev F := encPair Ws N

private theorem literal_flip_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem cells_poly : ComputableInPolyTime cells R Cs := by
  let raw := id' (encIn:=R)
  let head := headD (encA:=L) (encL:=R) ((0,true):Lit)
  let rest := listTail L
  let flip := map literal_flip_poly
  let flipRest := flip.comp rest
  let flipHead := literal_flip_poly.comp head
  let basePos := cons' head (const (encOut:=R) [])
  let baseNeg := cons' flipHead (const (encOut:=R) [])
  let yes := raw.prod (const (encOut:=O) (some true))
  let no := flip.prod (const (encOut:=O) (some false))
  let label := map ((fst R I).prod (const (encOut:=O) none))
  let left := label.comp (first_mismatch_poly.comp (basePos.prod (rest.prod (const 0))))
  let right := label.comp (first_mismatch_poly.comp (baseNeg.prod (flipRest.prod (const 0))))
  let full := cons' yes (cons' no (listAppend' left right))
  refine ((listIsEmpty' L).ite (const (encOut:=Cs) [([],some true)]) full).of_enc_eq ?_
  intro ls
  cases ls <;> simp [cells,Function.comp_apply,List.headD]

theorem state_pay_poly : ComputableInPolyTime (fun p : Int×Option Bool=>statePay p.1 p.2) (encPair I O) P := by
  let J := encPair I O
  let frame := fst J B
  let b := snd J B
  let w := frame.fst'
  let zero := const (encIn:=encPair J B) (encOut:=I) 0
  let body := b.ite (w.prod zero) (zero.prod w)
  refine (optionElimWithInput (body:=fun p : Int×Option Bool=>fun b=>if b then (p.1,0) else (0,p.1))
    (snd I O) (const (encOut:=P) (0,0)) body).of_enc_eq ?_
  rintro ⟨w,s⟩
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

theorem add_pay_poly : ComputableInPolyTime (fun p : Pay×Pay=>addPay p.1 p.2) (encPair P P) P := by
  let x := fst P P
  let y := snd P P
  exact (intBin_add' x.fst' y.fst').prod (intBin_add' x.snd' y.snd')

theorem combine_poly : ComputableInPolyTime (fun p : WeightedRow×List Packet=>combine p.1 p.2) X Ds := by
  let src := fst Y D
  let d := snd Y D
  let frame := src.fst'
  let cell := src.snd'
  let weight := frame.fst'.snd'
  let pay := state_pay_poly.comp (weight.prod cell.snd')
  let combined := add_pay_poly.comp (pay.prod d.snd')
  let emit := (listAppend' cell.fst' d.fst').prod combined
  let each := mapWithInput (f:=fun (p : (WeightedRow×List Packet)×Cell) d=>
      (p.2.1++d.1,addPay (statePay p.1.1.2 p.2.2) d.2)) (fst X C).snd' emit
  exact flatMapWithInput (f:=fun (p : WeightedRow×List Packet) c=>p.2.map (fun d=>
      (c.1++d.1,addPay (statePay p.1.2 c.2) d.2))) (cells_poly.comp (fst W Ds).fst') each

theorem packets_within_poly (k : Nat) : ComputableInPolyTime (packetsWithin k) Ws Ds := by
  induction k with
  | zero => exact const _
  | succ k ih =>
    let first := headD (encA:=W) (encL:=Ws) (([],0):WeightedRow)
    let rest := (listTail W)
    let result := combine_poly.comp (first.prod (ih.comp rest))
    refine ((listIsEmpty' W).ite (const (encOut:=Ds) [([],0,0)]) result).of_enc_eq ?_
    intro arms
    cases arms <;> simp [packetsWithin,Function.comp_apply,List.headD]

private theorem weight_min_poly : ComputableInPolyTime (fun p : Pay=>min p.1 p.2) P I := by
  let a := fst I I
  let b := snd I I
  refine ((intBin_le' a b).ite a b).of_enc_eq ?_
  intro p
  by_cases h : p.1≤p.2
  · simp [h]
  · simp [h,le_of_not_ge]

theorem summary_within_poly (k : Nat) : ComputableInPolyTime
    (fun p : Lit×WeightedFormula=>summaryWithin k p.1 p.2) A Ws := by
  let ps := (packets_within_poly k).comp (snd L Ws)
  let frame := fst A D
  let d := snd A D
  let emit := (cons' frame.fst' d.fst').prod (weight_min_poly.comp d.snd')
  exact mapWithInput (f:=fun (p : Lit×WeightedFormula) d=>(p.1::d.1,min d.2.1 d.2.2)) ps emit

theorem oriented_arms_poly : ComputableInPolyTime
    (fun p : WeightedFormula×Nat=>orientedArms p.1 p.2) F Ws := by
  let frame := fst F W
  let row := snd F W
  exact mapWithInput (f:=fun (p : WeightedFormula×Nat) r=>orient p.2 r)
    hits_poly (orient_poly.comp (frame.snd'.prod row))

theorem anchor_of_poly : ComputableInPolyTime anchorOf Ws L := by
  let first := headD (encA:=W) (encL:=Ws) (([],0):WeightedRow)
  exact (headD (encA:=L) (0,true)).comp first.fst'

theorem projected_at_poly (k : Nat) :
    ComputableInPolyTime (fun p : WeightedFormula×Nat=>projectedAt k p.1 p.2) F (encOption Ws) := by
  let d := degree_poly
  let arms := oriented_arms_poly
  let anchor := anchor_of_poly.comp arms
  let result := (optionSome Ws).comp (listAppend' ((summary_within_poly k).comp (anchor.prod arms)) rest_poly)
  let test := bool_and' (binary_lt' (const 0) d) (binary_le' d (const k))
  refine (test.ite result (const (encOut:=encOption Ws) none)).of_enc_eq ?_
  intro p
  by_cases h : 0<degree p.1 p.2 ∧ degree p.1 p.2≤k <;> simp [projectedAt,Function.comp_apply,h]

#print axioms cells_poly
#print axioms combine_poly
#print axioms packets_within_poly
#print axioms summary_within_poly
#print axioms projected_at_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General

