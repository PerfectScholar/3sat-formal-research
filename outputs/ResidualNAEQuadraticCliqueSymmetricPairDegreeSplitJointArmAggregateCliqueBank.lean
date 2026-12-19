import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAnchoredFeedbackRun

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations pins_hold)
set_option maxHeartbeats 4000000

abbrev CliqueFactor := List Nat×Int
abbrev CliqueBank := List CliqueFactor

def cliqueBankRows (bs : CliqueBank) : List Coupling :=
  bs.flatMap fun b=>uniform b.1 b.2

def cliqueFactorFloor (b : CliqueFactor) : Int := minimum b.2 b.1.length

def cliqueBankFloor (bs : CliqueBank) : Int := (bs.map cliqueFactorFloor).sum

def cliqueBankValid (bs : CliqueBank) : Bool :=
  bs.all fun b=>decide (0≤b.2) && (b.1.eraseDups==b.1)

theorem clique_bank_floor (bs : CliqueBank) (valid : cliqueBankValid bs=true) (a : Nat→Bool) :
    (cliqueBankFloor bs:ℚ)≤energyCost a (cliqueBankRows bs) := by
  induction bs with
  | nil => simp [cliqueBankFloor,cliqueBankRows,energyCost]
  | cons b bs ih =>
    have ok : (decide (0≤b.2) && (b.1.eraseDups==b.1))=true ∧ cliqueBankValid bs=true := by
      simpa only [cliqueBankValid,List.all_cons,Bool.and_eq_true] using valid
    have both := Bool.and_eq_true_iff.mp ok.1
    have pos : 0≤b.2 := of_decide_eq_true both.1
    have nd : b.1.Nodup := by
      rw [← beq_iff_eq.mp both.2]
      exact List.nodup_eraseDups _
    have fit : Feasible (evalInteger (uniform b.1 b.2) a,uniform b.1 b.2) :=
      ⟨a,by rw [evalInteger_exact]⟩
    have floor := (uniform_feasible b.1 nd b.2 _ pos).mp fit
    have read : (cliqueFactorFloor b:ℚ)≤energyCost a (uniform b.1 b.2) := by
      rw [← evalInteger_exact]
      exact_mod_cast floor
    have tail := ih ok.2
    simp only [cliqueBankFloor,List.map_cons,List.sum_cons,Int.cast_add,cliqueBankRows,List.flatMap_cons,
      energyCost,List.map_append,List.sum_append] at *
    exact add_le_add read tail

def cliquePairKeys (xs : List Nat) : List Key :=
  (List.range (xs.length/2)).map fun i=>(xs.getD (2*i) 0,xs.getD (2*i+1) 0)

theorem clique_pair_cons (x y : Nat) (xs : List Nat) :
    cliquePairKeys (x::y::xs)=(x,y)::cliquePairKeys xs := by
  unfold cliquePairKeys
  rw [show (x::y::xs).length/2=xs.length/2+1 by simp; omega,List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_def]
  congr 1

theorem clique_pair_balance (a : Nat→Bool) (xs : List Nat)
    (opposite : ∀ p∈cliquePairKeys xs,edgeBit a p=true) :
    (tally a xs)^2=((xs.length%2:Nat):ℚ) := by
  induction xs using List.twoStepInduction with
  | nil => norm_num [tally]
  | singleton x => cases h : a x <;> simp [tally,h,spin]
  | cons_cons x y xs ih =>
    rw [clique_pair_cons] at opposite
    have flip := opposite (x,y) (by simp)
    have rest := ih (fun p hp=>opposite p (by simp [hp]))
    have zero : spin (a x)+spin (a y)=0 := by
      cases ax : a x <;> cases ay : a y <;> simp_all [edgeBit,spin]
    have tallyEq : tally a (x::y::xs)=tally a xs := by
      simp only [tally,List.map_cons,List.sum_cons,Function.comp_apply] at *
      linarith
    rw [tallyEq,rest]
    congr 1
    simp
    omega

theorem clique_factor_floor_attained (a : Nat→Bool) (b : CliqueFactor)
    (opposite : ∀ p∈cliquePairKeys b.1,edgeBit a p=true) :
    energyCost a (uniform b.1 b.2)=(cliqueFactorFloor b:ℚ) := by
  have square := uniform_square a b.1 b.2
  rw [clique_pair_balance a b.1 opposite] at square
  have count : (2:ℚ)*(b.1.length/2:Nat)=(b.1.length:ℚ)-(b.1.length%2:Nat) := by
    have intEq : (2:Int)*((b.1.length/2:Nat):Int)=(b.1.length:Int)-((b.1.length%2:Nat):Int) := by omega
    have cast := congrArg (fun z : Int=>(z:ℚ)) intEq
    push_cast at cast
    exact cast
  simp only [cliqueFactorFloor,minimum,Int.cast_neg,Int.cast_mul,Int.cast_natCast]
  linear_combination square/2 + (b.2:ℚ)*count/2

def cliqueBankPins (bs : CliqueBank) : Pins :=
  bs.flatMap fun b=>(cliquePairKeys b.1).map fun p=>(p,true)

theorem clique_bank_floor_attained (bs : CliqueBank) (a : Nat→Bool)
    (fit : (equations (cliqueBankPins bs)).Holds a) :
    energyCost a (cliqueBankRows bs)=(cliqueBankFloor bs:ℚ) := by
  have all := (pins_hold _ _).mp fit
  induction bs with
  | nil => simp [cliqueBankFloor,cliqueBankRows,energyCost]
  | cons b bs ih =>
    have head := clique_factor_floor_attained a b (fun p hp=>all (p,true) (by
      simp only [cliqueBankPins,List.flatMap_cons,List.mem_append]
      exact Or.inl (List.mem_map_of_mem hp)))
    have tail : (equations (cliqueBankPins bs)).Holds a := (pins_hold _ _).mpr (fun p hp=>
      all p (by simp only [cliqueBankPins,List.flatMap_cons,List.mem_append]; exact Or.inr hp))
    have exactTail := ih tail ((pins_hold _ _).mp tail)
    simp only [cliqueBankRows,List.flatMap_cons,energyCost,List.map_append,List.sum_append,
      cliqueBankFloor,List.map_cons,List.sum_cons,Int.cast_add] at *
    rw [head,exactTail]

def cliqueBankDecision (bs : CliqueBank) (t : Int) : Option Bool :=
  if !cliqueBankValid bs then none
  else if t<cliqueBankFloor bs then some false
  else if XORSAT.solve (equations (cliqueBankPins bs)) then some true
  else none

theorem clique_bank_decision_exact {bs : CliqueBank} {t : Int} {out : Bool}
    (hit : cliqueBankDecision bs t=some out) :
    out=true↔Feasible (t,cliqueBankRows bs) := by
  by_cases valid : cliqueBankValid bs=true
  · by_cases low : t<cliqueBankFloor bs
    · have same : out=false := by simpa [cliqueBankDecision,valid,low] using hit.symm
      subst out
      have no : ¬Feasible (t,cliqueBankRows bs) := by
        rintro ⟨a,paid⟩
        have floor := clique_bank_floor bs valid a
        have lt : (t:ℚ)<(cliqueBankFloor bs:ℚ) := by exact_mod_cast low
        exact not_le_of_gt lt (floor.trans paid)
      simp [no]
    · cases fit : XORSAT.solve (equations (cliqueBankPins bs)) with
      | false => simp [cliqueBankDecision,valid,low,fit] at hit
      | true =>
        have same : out=true := by simpa [cliqueBankDecision,valid,low,fit] using hit.symm
        subst out
        obtain ⟨a,model⟩ := (XORSAT.solve_eq_true_iff _).mp fit
        have read := clique_bank_floor_attained bs a model
        have le : (cliqueBankFloor bs:ℚ)≤(t:ℚ) := by exact_mod_cast (le_of_not_gt low)
        simp only [true_iff]
        exact ⟨a,read.le.trans le⟩
  · simp [cliqueBankDecision,valid] at hit

theorem clique_bank_decision_complete_of_pairs {bs : CliqueBank} (valid : cliqueBankValid bs=true)
    (compatible : XORSAT.solve (equations (cliqueBankPins bs))=true) (t : Int) :
    cliqueBankDecision bs t=some (decide (cliqueBankFloor bs≤t)) := by
  by_cases low : t<cliqueBankFloor bs <;> simp [cliqueBankDecision,valid,low,compatible,not_le_of_gt,le_of_not_gt]

def cliqueFactorCandidate (es : List Coupling) (r : Coupling) : CliqueFactor :=
  ((liveNames es).filter fun x=>x==r.1.1 || x==r.1.2 ||
    (TwoClasses.lookupWeight es r.1.1 x==r.2 && TwoClasses.lookupWeight es r.1.2 x==r.2),r.2)

def discoverCliqueBank (es : List Coupling) : CliqueBank :=
  (es.map (cliqueFactorCandidate es)).eraseDups

def cliqueEnergyEqual (e r : Energy) : Bool :=
  e.1==r.1 && e.2.all r.2.contains && r.2.all e.2.contains

def cliqueBankCheck (e : Energy) (bs : CliqueBank) : Bool :=
  cliqueEnergyEqual (Budget.normalize (e.1,cliqueBankRows bs)) (Budget.normalize e)

theorem clique_energy_equal_exact {e r : Energy} (canE : Fixed.Canonical e.2)
    (canR : Fixed.Canonical r.2) (fit : cliqueEnergyEqual e r=true) (a : Nat→Bool) :
    (energyCost a e.2≤(e.1:ℚ))↔(energyCost a r.2≤(r.1:ℚ)) := by
  simp only [cliqueEnergyEqual,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at fit
  have perm : e.2.Perm r.2 :=
    (List.perm_ext_iff_of_nodup (List.Nodup.of_map Prod.fst canE.1) (List.Nodup.of_map Prod.fst canR.1)).mpr
      (fun v=>⟨fit.1.2 v,fit.2 v⟩)
  have cost : energyCost a e.2=energyCost a r.2 := (perm.map (couplingCost a)).sum_eq
  rw [cost,fit.1.1]

theorem clique_bank_check_exact {e : Energy} {bs : CliqueBank} (fit : cliqueBankCheck e bs=true) :
    Feasible (e.1,cliqueBankRows bs)↔Feasible e := by
  apply exists_congr
  intro a
  exact (Budget.normalize_exact a (e.1,cliqueBankRows bs)).symm.trans
    ((clique_energy_equal_exact (Fixed.normalize_canonical _) (Fixed.normalize_canonical _) fit a).trans
      (Budget.normalize_exact a e))

def aggregateCliqueDecide (e : Energy) : Option Bool :=
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  if cliqueBankCheck r bs then cliqueBankDecision bs r.1 else none

theorem aggregate_clique_decide_exact {e : Energy} {out : Bool} (hit : aggregateCliqueDecide e=some out) :
    out=true↔Feasible e := by
  let r := Budget.normalize e
  let bs := discoverCliqueBank r.2
  by_cases fit : cliqueBankCheck r bs=true
  · have found : cliqueBankDecision bs r.1=some out := by simpa [aggregateCliqueDecide,r,bs,fit] using hit
    exact (clique_bank_decision_exact found).trans ((clique_bank_check_exact fit).trans
      (exists_congr (fun a=>Budget.normalize_exact a e)))
  · simp [aggregateCliqueDecide,r,bs,fit] at hit

#print axioms clique_bank_floor
#print axioms clique_pair_balance
#print axioms clique_bank_floor_attained
#print axioms clique_bank_decision_exact
#print axioms clique_bank_decision_complete_of_pairs
#print axioms aggregate_clique_decide_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

