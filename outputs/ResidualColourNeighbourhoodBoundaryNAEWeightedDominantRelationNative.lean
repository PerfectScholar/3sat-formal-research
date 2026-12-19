import ResidualColourNeighbourhoodBoundaryNAEWeightedDominantRelation

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Dominant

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
private abbrev X := encPair N L
private abbrev F := encPair X Ws
private abbrev Y := encPair Ws N
private abbrev M := encPair Y W
private abbrev O := encOption Ws

theorem replace_lit_poly : ComputableInPolyTime
    (fun p : (Nat×Lit)×Lit=>replaceLit p.1.1 p.1.2 p.2) (encPair X L) L := by
  let frame := fst X L
  let q := snd X L
  let l := frame.snd'
  let replacement := l.fst'.prod (bool_not.comp (beq q.snd' l.snd'))
  refine ((beq q.fst' frame.fst').ite replacement q).of_enc_eq ?_
  intro p
  by_cases h : p.2.1=p.1.1
  · simp [replaceLit,h,Function.comp_apply]
    cases p.2.2 <;> cases p.1.2.2 <;> rfl
  · simp [replaceLit,h]

theorem replace_row_poly : ComputableInPolyTime
    (fun p : (Nat×Lit)×Row=>replaceRow p.1.1 p.1.2 p.2) (encPair X R) R := by
  let frame := (fst (encPair X R) L).fst'
  let q := snd (encPair X R) L
  exact mapWithInput (f:=fun (p : (Nat×Lit)×Row) (q : Lit)=>replaceLit p.1.1 p.1.2 q) (snd X R)
    (replace_lit_poly.comp (frame.prod q))

theorem replace_poly : ComputableInPolyTime
    (fun p : (Nat×Lit)×WeightedFormula=>replace p.1.1 p.1.2 p.2) F Ws := by
  let frame := (fst F W).fst'
  let q := snd F W
  let row := replace_row_poly.comp (frame.prod q.fst')
  exact mapWithInput (f:=fun (p : (Nat×Lit)×WeightedFormula) (q : WeightedRow)=>
    (replaceRow p.1.1 p.1.2 q.1,q.2)) (snd X Ws) (row.prod q.snd')

private theorem flip_poly : ComputableInPolyTime opposite L L :=
  (fst N B).prod (bool_not.comp (snd N B))

private theorem tautology_poly : ComputableInPolyTime tautology R B := by
  let frame := fst R L
  let l := snd R L
  exact anyWithInput (test:=fun (r : Row) l=>r.contains (opposite l)) (id' (encIn:=R))
    (contains frame (flip_poly.comp l))

private theorem carries_poly : ComputableInPolyTime (fun p : Nat×WeightedRow=>carries p.1 p.2.1)
    (encPair N W) B :=
  contains ((map (fst N B)).comp (snd N W).fst') (fst N W)

theorem hazard_poly : ComputableInPolyTime (fun p : (Nat×Lit)×WeightedRow=>hazard p.1.1 p.1.2 p.2)
    (encPair X W) B := by
  let frame := fst X W
  let r := snd X W
  let row := replace_row_poly.comp (frame.prod r.fst')
  exact bool_and' (carries_poly.comp (frame.fst'.prod r)) (bool_not.comp (tautology_poly.comp row))

theorem danger_poly : ComputableInPolyTime (fun p : (Nat×Lit)×WeightedFormula=>danger p.1.1 p.1.2 p.2) F I := by
  let frame := (fst F W).fst'
  let r := snd F W
  let kept := filterWithInput (test:=fun (p : (Nat×Lit)×WeightedFormula) (r : WeightedRow)=>hazard p.1.1 p.1.2 r) (snd X Ws)
    (hazard_poly.comp (frame.prod r))
  exact intBin_sum.comp ((map (snd R I)).comp kept)

theorem anchor_poly : ComputableInPolyTime (fun p : Nat×WeightedRow=>anchor p.1 p.2) (encPair N W) L :=
  (headD (encA:=L) (0,true)).comp orient_poly.fst'

theorem ready_poly : ComputableInPolyTime (fun p : (WeightedFormula×Nat)×WeightedRow=>ready p.1.1 p.1.2 p.2) M B := by
  let frame := fst Y W
  let f := frame.fst'
  let v := frame.snd'
  let r := snd Y W
  let found := carries_poly.comp (v.prod r)
  let l := anchor_poly.comp (v.prod r)
  let rest := Opposed.erase_poly.comp (f.prod r)
  let danger := danger_poly.comp ((v.prod l).prod rest)
  let two := beq ((length_list_binary L).comp r.fst') (const 2)
  exact bool_and' (bool_and' found two) (intBin_le' danger r.snd')

theorem select_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>select p.1 p.2) Y (encOption W) :=
  findWithInput (test:=fun (p : WeightedFormula×Nat) r=>ready p.1 p.2 r) (fst Ws N) ready_poly

theorem raw_at_poly : ComputableInPolyTime (fun p : WeightedFormula×Nat=>rawAt p.1 p.2) Y O := by
  let frame := fst Y W
  let f := frame.fst'
  let v := frame.snd'
  let r := snd Y W
  let l := anchor_poly.comp (v.prod r)
  let rest := Opposed.erase_poly.comp (f.prod r)
  let body := (optionSome Ws).comp (replace_poly.comp ((v.prod l).prod rest))
  refine (optionElimWithInput (body:=fun (p : WeightedFormula×Nat) r=>some (replace p.2 (anchor p.2 r) (p.1.erase r)))
    select_poly (const (encOut:=O) none) body).of_enc_eq ?_
  intro p
  cases h : select p.1 p.2 <;> simp [rawAt,h]

#print axioms replace_poly
#print axioms danger_poly
#print axioms raw_at_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Dominant

