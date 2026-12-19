import ResidualNAEQuadraticSignedBalanceRankTwoNative
import ResidualNAEQuadraticSignedBalancePrimitiveModFourNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ReducedReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances HoldsBalances encVertices encBalances)
open Feedback (State Models)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (pins_hold equations)
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def isEven (r : Vertices) : Bool := decide (r.length%2=0)
def evenRows (rs : Balances) : Balances := rs.filter isEven
def oddRows (rs : Balances) : Balances := rs.filter (fun r=> !isEven r)

/-- Component of the equation bank which is eligible for exact row-span
elimination. Other rows retain their original meaning. -/
def reduceEven (rs : Balances) : Balances :=
  match RankTwo.reduce (evenRows rs) with
  | none => rs
  | some out => out++oddRows rs

theorem split_exact (rs : Balances) (a : Nat→Bool) :
    HoldsBalances a (evenRows rs) ∧ HoldsBalances a (oddRows rs)↔HoldsBalances a rs := by
  constructor
  · rintro ⟨ev,od⟩ r rm
    cases h : isEven r
    · exact od r (List.mem_filter.mpr ⟨rm,by simp [h]⟩)
    · exact ev r (List.mem_filter.mpr ⟨rm,h⟩)
  · intro fit
    exact ⟨fun r rm=>fit r (List.mem_filter.mp rm).1,fun r rm=>fit r (List.mem_filter.mp rm).1⟩

theorem reduce_even_exact (rs : Balances) (a : Nat→Bool) :
    HoldsBalances a (reduceEven rs)↔HoldsBalances a rs := by
  cases h : RankTwo.reduce (evenRows rs) with
  | none => simp [reduceEven,h]
  | some out =>
    rw [reduceEven,h]
    have append : HoldsBalances a (out++oddRows rs)↔
        HoldsBalances a out ∧ HoldsBalances a (oddRows rs) := by
      simp only [HoldsBalances,List.forall_mem_append]
    exact append.trans ((and_congr (RankTwo.reduce_exact (evenRows rs) out h a) Iff.rfl).trans (split_exact rs a))

def overlap (r s : Vertices) : Bool :=
  (r.map Prod.fst).any (fun x=>(s.map Prod.fst).contains x)

def pairLive (p : Vertices×Vertices) : Bool :=
  if overlap p.1 p.2 then JointReach.decideJoint p.1 p.2 else true

def localLive (rs : Balances) : Bool :=
  rs.all Reach.decideRow && (CliqueBalance.pairs rs).all pairLive

theorem pair_mem {rs : Balances} {p : Vertices×Vertices} (h : p∈CliqueBalance.pairs rs) :
    p.1∈rs ∧ p.2∈rs := by
  induction rs with
  | nil => contradiction
  | cons r rs ih =>
    rw [CliqueBalance.pairs_cons] at h
    rcases List.mem_append.mp h with head|tail
    · obtain ⟨s,sm,rfl⟩ := List.mem_map.mp head
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ sm⟩
    · have h := ih tail
      exact ⟨List.mem_cons_of_mem _ h.1,List.mem_cons_of_mem _ h.2⟩

theorem local_of_model (rs : Balances) (a : Nat→Bool) (fit : HoldsBalances a rs) :
    localLive rs=true := by
  unfold localLive
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr (fun r rm=>(Reach.decide_row_exact r).mpr ⟨a,fit r rm⟩),?_⟩
  apply List.all_eq_true.mpr
  intro p pm
  have belongs := pair_mem pm
  have yes := (JointReach.decide_joint_exact p.1 p.2).mpr ⟨a,fit p.1 belongs.1,fit p.2 belongs.2⟩
  simp [pairLive,yes]

theorem empty_pins (rs : Balances) (a : Nat→Bool) : Models ([],rs) a↔HoldsBalances a rs := by
  simp [Models,pins_hold]

def decideReduced (k : Nat) (rs : Balances) : Option Bool :=
  if rs.length≤2 then some (RankTwo.solveSmall rs)
  else if !PrimitiveModFour.consistent ([],rs) then some false
  else if !localLive rs then some false
  else Gram.solve k ([],rs)

theorem decide_reduced_exact (k : Nat) (rs : Balances) (b : Bool) (hit : decideReduced k rs=some b) :
    b=true↔∃ a : Nat→Bool,HoldsBalances a rs := by
  by_cases small : rs.length≤2
  · have eq : RankTwo.solveSmall rs=b := by simpa [decideReduced,small] using hit
    rw [←eq,RankTwo.solve_small_exact rs small]
  · cases modular : PrimitiveModFour.consistent ([],rs) with
    | false =>
      have eq : b=false := by simpa [decideReduced,small,modular] using hit.symm
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,fit⟩
      have h := PrimitiveModFour.consistent_of_model ([],rs) a ((empty_pins rs a).mpr fit)
      rw [modular] at h
      contradiction
    | true =>
      cases checkedLocal : localLive rs with
      | false =>
        have eq : b=false := by simpa [decideReduced,small,modular,checkedLocal] using hit.symm
        subst b
        simp only [Bool.false_eq_true,false_iff]
        rintro ⟨a,fit⟩
        have h := local_of_model rs a fit
        rw [checkedLocal] at h
        contradiction
      | true =>
        have good : Gram.solve k ([],rs)=some b := by simpa [decideReduced,small,modular,checkedLocal] using hit
        exact (Gram.solve_exact k _ b good).trans (exists_congr (empty_pins rs))

def solve (k : Nat) (s : State) : Option Bool := decideReduced k (reduceEven (Gram.rows s))

theorem solve_exact (k : Nat) (s : State) (b : Bool) (hit : solve k s=some b) :
    b=true↔∃ a,Models s a :=
  (decide_reduced_exact k _ b hit).trans (exists_congr (fun a=>
    (reduce_even_exact (Gram.rows s) a).trans (Gram.models_rows s a)))

theorem solve_covered (k : Nat) (s : State) (h : (reduceEven (Gram.rows s)).length≤2) :
    ∃ b,solve k s=some b := ⟨RankTwo.solveSmall (reduceEven (Gram.rows s)),by simp [solve,decideReduced,h]⟩

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encVertices
private abbrev RS := encBalances
private abbrev S := Feedback.encState
private abbrev O := encOption B
private abbrev P := encPair R R

theorem is_even_poly : ComputableInPolyTime isEven R B := by
  refine (beq (binary_mod' (length_list_binary L) (const 2)) (const 0)).of_enc_eq ?_
  intro r
  by_cases h : r.length%2=0 <;> simp [isEven,h]

theorem even_rows_poly : ComputableInPolyTime evenRows RS RS := filter is_even_poly

theorem odd_rows_poly : ComputableInPolyTime oddRows RS RS := filter (bool_not.comp is_even_poly)

attribute [local irreducible] RankTwo.reduce in
theorem reduce_even_poly : ComputableInPolyTime reduceEven RS RS := by
  let pre := RankTwo.reduce_poly.comp even_rows_poly
  let body := listAppend' (snd RS RS) (odd_rows_poly.comp (fst RS RS))
  refine (optionElimWithInput (body:=fun rs out=>out++oddRows rs) pre id' body).of_enc_eq ?_
  intro rs
  cases h : RankTwo.reduce (evenRows rs) <;> simp [reduceEven,h]

theorem overlap_poly : ComputableInPolyTime (fun p : Vertices×Vertices=>overlap p.1 p.2) P B := by
  let ns := map (fst N B)
  exact anyWithInput (test:=fun (p : Vertices×Vertices) x=>(p.2.map Prod.fst).contains x)
    (ns.comp (fst R R)) (contains (ns.comp (fst P N).snd') (snd P N))

theorem pair_live_poly : ComputableInPolyTime pairLive P B :=
  overlap_poly.ite JointReach.decide_joint_poly (const true)

theorem local_live_poly : ComputableInPolyTime localLive RS B := by
  let one := allWithInput (test:=fun (_ : Balances) r=>Reach.decideRow r) id'
    (Reach.decide_row_poly.comp (snd RS R))
  let two := allWithInput (test:=fun (_ : Balances) p=>pairLive p) (CliqueBalance.pairs_poly R)
    (pair_live_poly.comp (snd RS P))
  refine (one.ite two (const false)).of_enc_eq ?_
  intro rs
  cases h : rs.all Reach.decideRow <;> simp [localLive,h]

attribute [local irreducible] RankTwo.solveSmall PrimitiveModFour.consistent localLive Gram.solve in
theorem decide_reduced_poly (k : Nat) : ComputableInPolyTime (decideReduced k) RS O := by
  let state := (const (encOut:=encPins) []).prod (id' (encIn:=RS))
  let small := binary_le' (length_list_binary R) (const 2)
  let modFour := bool_not.comp (PrimitiveModFour.consistent_poly.comp state)
  let failedLocal := bool_not.comp local_live_poly
  refine (small.ite ((optionSome B).comp RankTwo.solve_small_poly)
    (modFour.ite (const (some false)) (failedLocal.ite (const (some false)) ((Gram.solve_poly k).comp state)))).of_enc_eq ?_
  intro rs
  simp [decideReduced,Function.comp_def]

attribute [local irreducible] decideReduced reduceEven in
theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) S O :=
  (decide_reduced_poly k).comp (reduce_even_poly.comp Gram.rows_poly)

#print axioms reduce_even_exact
#print axioms local_of_model
#print axioms solve_exact
#print axioms solve_covered
#print axioms reduce_even_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.ReducedReach
