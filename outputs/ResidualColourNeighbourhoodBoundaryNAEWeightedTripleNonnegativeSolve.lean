import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleNonnegativeNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def pruneZero (f : WeightedFormula) : WeightedFormula :=
  f.filter (fun r=>r.2!=0)

theorem prune_zero_cost (f : WeightedFormula) (a : Nat→Bool) : cost (pruneZero f) a=cost f a := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    by_cases w : r.2=0
    · have h : penalty r.2 r.1 a=0 := by simp [w,penalty]
      change cost (pruneZero (r::rs)) a=penalty r.2 r.1 a+cost rs a
      have eq : pruneZero (r::rs)=pruneZero rs := by simp [pruneZero,w]
      rw [eq,ih,h,zero_add]
    · have eq : pruneZero (r::rs)=r::pruneZero rs := by simp [pruneZero,w]
      rw [eq]
      change penalty r.2 r.1 a+cost (pruneZero rs) a=penalty r.2 r.1 a+cost rs a
      rw [ih]

def prepare (f : WeightedFormula) : WeightedFormula := pruneZero (canonical f)

theorem prepare_cost (f : WeightedFormula) (a : Nat→Bool) : cost (prepare f) a=cost f a :=
  (prune_zero_cost (canonical f) a).trans (canonical_cost f a)

theorem prepare_valid (f : WeightedFormula) (nn : ∀ r∈f,0≤r.2) : valid (prepare f)=true := by
  apply List.all_eq_true.mpr
  intro r rm
  exact decide_eq_true ((canonical_good f nn r (List.mem_filter.mp rm).1).2.2)

theorem prepare_exact (f : WeightedFormula) (b : Int) : FeasibleAt (prepare f) b↔FeasibleAt f b :=
  exists_congr (fun a=>by rw [prepare_cost])

def tryPositive (f : WeightedFormula) (budget : Int) (v : Nat) : Option Bool :=
  match attemptPositive f v with
  | some g => solve (prepare g) budget
  | none => none

theorem try_positive_exact (f : WeightedFormula) (budget : Int) (v : Nat) (b : Bool)
    (hit : tryPositive f budget v=some b) : b=true↔FeasibleAt f budget := by
  cases h : attemptPositive f v with
  | none => simp [tryPositive,h] at hit
  | some g =>
    have answer : solve (prepare g) budget=some b := by simpa [tryPositive,h] using hit
    exact (solve_exact _ _ _ answer).trans ((prepare_exact g budget).trans (attempt_positive_sound f g v budget h).symm)

def positiveReplies (f : WeightedFormula) (budget : Int) : List (Option Bool) :=
  (names f).map (tryPositive f budget)

def scanPositive (f : WeightedFormula) (budget : Int) : Option Bool :=
  let xs := positiveReplies f budget
  if xs.contains (some true) then some true
  else if xs.contains (some false) then some false else none

theorem scan_positive_exact (f : WeightedFormula) (budget : Int) (b : Bool)
    (hit : scanPositive f budget=some b) : b=true↔FeasibleAt f budget := by
  by_cases yes : some true∈positiveReplies f budget
  · have eq : b=true := by simpa [scanPositive,yes] using hit.symm
    subst b
    obtain ⟨v,_,h⟩ := List.mem_map.mp yes
    exact try_positive_exact f budget v true h
  · by_cases no : some false∈positiveReplies f budget
    · have eq : b=false := by simpa [scanPositive,yes,no] using hit.symm
      subst b
      obtain ⟨v,_,h⟩ := List.mem_map.mp no
      exact try_positive_exact f budget v false h
    · simp [scanPositive,yes,no] at hit

def solvePositive (f : WeightedFormula) (budget : Int) : Option Bool :=
  if valid f then
    (solveAugmented f budget).orElse fun _=>
      let g := prepare f
      (solve g budget).orElse fun _=>scanPositive (run g) budget
  else none

theorem solve_positive_exact (f : WeightedFormula) (budget : Int) (b : Bool)
    (hit : solvePositive f budget=some b) : b=true↔FeasibleAt f budget := by
  by_cases good : valid f=true
  · cases h : solveAugmented f budget with
    | some c =>
      have answer : solveAugmented f budget=some b := by simpa [solvePositive,good,h] using hit
      exact solve_augmented_exact _ _ _ answer
    | none =>
      have nn : ∀ r∈f,0≤r.2 := by simpa [valid,List.all_eq_true] using good
      have validG : valid (prepare f)=true := prepare_valid f nn
      have nnG : ∀ r∈prepare f,0≤r.2 := by simpa [valid,List.all_eq_true] using validG
      cases k : solve (prepare f) budget with
      | some c =>
        have answer : solve (prepare f) budget=some b := by simpa [solvePositive,good,h,k] using hit
        exact (solve_exact _ _ _ answer).trans (prepare_exact f budget)
      | none =>
        have answer : scanPositive (run (prepare f)) budget=some b := by simpa [solvePositive,good,h,k] using hit
        exact (scan_positive_exact _ _ _ answer).trans ((run_exact _ budget nnG).trans (prepare_exact f budget))
  · simp [solvePositive,good] at hit

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev R := encClause N
private abbrev W := encPair R I
private abbrev Ws := encList W
private abbrev O := encOption B
private abbrev Os := encList O
private abbrev Z := encPair Ws I
private abbrev Q := encPair Z N

theorem prune_zero_poly : ComputableInPolyTime pruneZero Ws Ws :=
  filter (bool_not.comp (beq (snd R I) (const 0)))

theorem prepare_poly : ComputableInPolyTime prepare Ws Ws :=
  prune_zero_poly.comp canonical_poly

theorem try_positive_poly : ComputableInPolyTime
    (fun p : (WeightedFormula×Int)×Nat=>tryPositive p.1.1 p.1.2 p.2) Q O := by
  let frame := fst Z N
  let v := snd Z N
  let found := attempt_positive_poly.comp (frame.fst'.prod v)
  let input := fst Q Ws
  let output := snd Q Ws
  let body := solve_poly.comp ((prepare_poly.comp output).prod input.fst'.snd')
  refine (optionElimWithInput
    (body:=fun p : (WeightedFormula×Int)×Nat=>fun g=>solve (prepare g) p.1.2)
    found (const (encOut:=O) none) body).of_enc_eq ?_
  intro p
  cases h : attemptPositive p.1.1 p.2 <;> simp [tryPositive,Function.comp_apply,h]

theorem positive_replies_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>positiveReplies p.1 p.2) Z Os :=
  mapWithInput (f:=fun (p : WeightedFormula×Int) v=>tryPositive p.1 p.2 v)
    (names_poly.comp (fst Ws I)) try_positive_poly

theorem scan_positive_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>scanPositive p.1 p.2) Z O := by
  let xs := positive_replies_poly
  exact (contains xs (const (encOut:=O) (some true))).ite (const (encOut:=O) (some true))
    ((contains xs (const (encOut:=O) (some false))).ite (const (encOut:=O) (some false)) (const none))

theorem solve_positive_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>solvePositive p.1 p.2) Z O := by
  let f := fst Ws I
  let t := snd Ws I
  let g := prepare_poly.comp f
  let older := solve_augmented_poly
  let old := solve_poly.comp (g.prod t)
  let newer := scan_positive_poly.comp ((run_poly.comp g).prod t)
  let once := optionElimWithInput (body:=fun (_ : WeightedFormula×Int) b=>some b)
    old newer ((optionSome B).comp (snd Z B))
  let all := optionElimWithInput (body:=fun (_ : WeightedFormula×Int) b=>some b)
    older once ((optionSome B).comp (snd Z B))
  refine ((valid_poly.comp f).ite all (const (encOut:=O) none)).of_enc_eq ?_
  intro p
  by_cases good : valid p.1=true
  · cases h : solveAugmented p.1 p.2 <;> cases k : solve (prepare p.1) p.2 <;>
      simp [solvePositive,good,h,k,Function.comp_apply]
  · simp [solvePositive,good,Function.comp_apply]

def survivingOverlap : WeightedFormula :=
  [([(4,true),(2,false),(5,true)],3),
   ([(3,false),(2,false),(5,true)],3),
   ([(4,true),(5,true),(3,true),(2,false)],1),
   ([(1,true),(4,true),(5,false),(6,true)],1),
   ([(1,true),(6,false),(3,false)],2),
   ([(1,true),(2,true),(6,false)],1)]

theorem surviving_overlap_control :
    solveAugmented survivingOverlap 0=none ∧
      solvePositive survivingOverlap 0=some true := by decide +kernel

theorem surviving_overlap_signed :
    (match attempt survivingOverlap 1 with
     | none=>false
     | some g=> !(valid (canonical g)))=true := by decide +kernel

def survivingOverlapNo : WeightedFormula :=
  [([(2,true),(4,false),(1,true),(3,false)],2),
   ([(1,true),(5,true)],1),
   ([(4,true),(5,true)],3),
   ([(1,false),(5,false)],1),
   ([(4,false),(3,false),(5,true),(2,true)],2),
   ([(2,true),(3,true)],1),
   ([(5,false),(4,true)],2)]

theorem surviving_overlap_no_control :
    solveAugmented survivingOverlapNo 0=none ∧
      solvePositive survivingOverlapNo 0=some false := by decide +kernel

#print axioms prepare_cost
#print axioms prepare_poly
#print axioms try_positive_exact
#print axioms solve_positive_exact
#print axioms solve_positive_poly
#print axioms surviving_overlap_control
#print axioms surviving_overlap_signed
#print axioms surviving_overlap_no_control

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative

