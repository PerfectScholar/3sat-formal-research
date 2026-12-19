import ResidualColourNeighbourhoodBoundaryNAEWeightedOpposedTransfer

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Opposed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev P := encPair W W
private abbrev Ps := encList P
private abbrev X := encPair Ws N
private abbrev V := encPair N P
private abbrev O := encOption Ws

private theorem literal_flip_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

theorem opposed_poly : ComputableInPolyTime (fun p : Row×Row=>opposed p.1 p.2) (encPair R R) B := by
  let Y := encPair R R
  let frame := fst Y L
  let l := snd Y L
  let flip := literal_flip_poly.comp l
  let forward := allWithInput (test:=fun (p : Row×Row) l=>p.2.contains (opposite l))
    (fst R R) (contains frame.snd' flip)
  let backward := allWithInput (test:=fun (p : Row×Row) l=>p.1.contains (opposite l))
    (snd R R) (contains frame.fst' flip)
  exact bool_and' forward backward

theorem source_poly : ComputableInPolyTime (fun p : Nat×WeightedRow=>source p.1 p.2) (encPair N W) W := by
  let v := fst N W
  let r := snd N W
  exact (cons' (v.prod (const (encOut:=B) true)) r.fst').prod r.snd'

theorem transfer_poly :
    ComputableInPolyTime (fun p : Nat×WeightedRow×WeightedRow=>transfer p.1 p.2.1 p.2.2)
      V Ws := by
  let v := fst N P
  let r := (snd N P).fst'
  let s := (snd N P).snd'
  let nextS := source_poly.comp (v.prod (s.fst'.prod (intBin_sub' s.snd' r.snd')))
  let nextR := source_poly.comp (v.prod (r.fst'.prod (intBin_sub' r.snd' s.snd')))
  let one := cons' r (cons' nextS (const (encOut:=Ws) []))
  let two := cons' s (cons' nextR (const (encOut:=Ws) []))
  refine ((intBin_le' r.snd' s.snd').ite one two).of_enc_eq ?_
  intro p
  by_cases h : p.2.1.2 ≤ p.2.2.2 <;> simp [transfer,h,Function.comp_apply]

theorem erase_poly : ComputableInPolyTime (fun p : WeightedFormula×WeightedRow=>p.1.erase p.2)
    (encPair Ws W) Ws := by
  let X := encPair Ws W
  let J := encPair W U
  let env := fst X J
  let loc := snd X J
  have indices := (zipIdx W).comp (fst Ws W)
  have found := findWithInput (test:=fun (p : WeightedFormula×WeightedRow) q=>q.1==p.2)
    indices (beq loc.fst' env.snd')
  have rest := listAppend' (listTakeWithInput env.fst' loc.snd')
    (listDropWithInput env.fst' (unary_add' loc.snd' (const 1)))
  refine (optionElimWithInput (body:=fun p q=>p.1.take q.2++p.1.drop (q.2+1))
    found (fst Ws W) rest).of_enc_eq ?_
  intro p
  simp only [Function.comp_def]
  rw [List.erase_eq_eraseIdx,List.idxOf?,List.findIdx?_eq_fst_find?_zipIdx]
  cases p.1.zipIdx.find? (fun q=>q.1==p.2) with
  | none => rfl
  | some loc => simp only [Option.elim_some,Option.map_some,List.eraseIdx_eq_take_drop_succ]

theorem pairs_poly : ComputableInPolyTime pairs Ws Ps := by
  let X := encPair Ws W
  let remaining := erase_poly
  let make := mapWithInput (f:=fun (p : WeightedFormula×WeightedRow) s=>(p.2,s))
    remaining ((fst X W).snd'.prod (snd X W))
  exact flatMapWithInput (f:=fun f r=>(f.erase r).map (fun s=>(r,s))) (id' (encIn:=Ws)) make

private theorem carries_poly : ComputableInPolyTime (fun p : Nat×WeightedRow=>carries p.1 p.2.1)
    (encPair N W) B :=
  contains ((map (fst N B)).comp (snd N W).fst') (fst N W)

theorem ready_poly : ComputableInPolyTime (fun p : Nat×Pair=>ready p.1 p.2) V B := by
  let v := fst N P
  let r := (snd N P).fst'
  let s := (snd N P).snd'
  let rp := v.prod r
  let sp := v.prod s
  let op := opposed_poly.comp ((orient_poly.comp rp).fst'.prod (orient_poly.comp sp).fst')
  exact bool_and' (bool_and' (carries_poly.comp rp) (carries_poly.comp sp)) op

theorem select_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>select p.1 p.2)
    X (encOption P) := by
  let frame := fst X P
  let pair := snd X P
  exact findWithInput (test:=fun (p : WeightedFormula×Nat) q=>ready p.2 q)
    (pairs_poly.comp (fst Ws N)) (ready_poly.comp (frame.snd'.prod pair))

theorem raw_at_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>rawAt p.1 p.2) X O := by
  let frame := fst X P
  let v := frame.snd'
  let f := frame.fst'
  let r := (snd X P).fst'
  let s := (snd X P).snd'
  let rest := erase_poly.comp ((erase_poly.comp (f.prod r)).prod s)
  let debit := transfer_poly.comp (v.prod ((orient_poly.comp (v.prod r)).prod (orient_poly.comp (v.prod s))))
  let body := (optionSome Ws).comp (listAppend' debit rest)
  refine (optionElimWithInput
    (body:=fun (p : WeightedFormula×Nat) (q : Pair)=>some (transfer p.2 (orient p.2 q.1) (orient p.2 q.2)++
      (p.1.erase q.1).erase q.2)) select_poly (const (encOut:=O) none) body).of_enc_eq ?_
  intro p
  cases h : select p.1 p.2 <;> simp [rawAt,h]

theorem attempt_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>attempt p.1 p.2) X O := by
  let f := fst Ws N
  let v := snd Ws N
  let reply := raw_at_poly.comp ((prepare_poly.comp f).prod v)
  let body := (optionSome Ws).comp (prepare_poly.comp (snd X Ws))
  let result := optionElimWithInput (body:=fun (_ : WeightedFormula×Nat) g=>some (prepare g)) reply
    (const (encOut:=O) none) body
  refine ((valid_poly.comp f).ite result (const (encOut:=O) none)).of_enc_eq ?_
  intro p
  by_cases h : valid p.1=true
  · cases e : rawAt (prepare p.1) p.2 <;> simp [attempt,h,e,Function.comp_apply]
  · simp [attempt,h]

#print axioms opposed_poly
#print axioms transfer_poly
#print axioms pairs_poly
#print axioms raw_at_poly
#print axioms attempt_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Opposed

