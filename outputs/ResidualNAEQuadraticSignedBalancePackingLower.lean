import ResidualNAEQuadraticSignedBalanceGramNative
import Mathlib.Data.Fintype.Card

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PackingLower

open scoped BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

def ternary {n : Nat} (d : Fin n→Int) : Prop := ∀ i,d i= -1∨d i=0∨d i=1

def separates {n : Nat} (w : Fin n→Int) : Prop :=
  ∀ d : Fin n→Int,ternary d→(∑ i,w i*d i)=0→∀ i,d i=0

def selected {n : Nat} (w : Fin n→Nat) (a : Fin n→Bool) : Nat :=
  ∑ i,if a i then w i else 0

theorem selected_bound {n : Nat} (w : Fin n→Nat) (a : Fin n→Bool) :
    selected w a≤∑ i,w i := by
  apply Finset.sum_le_sum
  intro i _
  split <;> omega

def digit (b : Bool) : Int := if b then 1 else 0

theorem selected_cast {n : Nat} (w : Fin n→Nat) (a : Fin n→Bool) :
    (selected w a:Int)=∑ i,(w i:Int)*digit (a i) := by
  unfold selected
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  cases a i <;> simp [digit]

theorem positive_injective {n : Nat} (w : Fin n→Nat)
    (sep : separates (fun i=>(w i:Int))) : Function.Injective (selected w) := by
  intro a b eq
  let d : Fin n→Int := fun i=>digit (a i)-digit (b i)
  have td : ternary d := by
    intro i
    cases ha : a i <;> cases hb : b i <;> simp [d,digit,ha,hb]
  have sumZero : (∑ i,(w i:Int)*d i)=0 := by
    have castEq : (selected w a:Int)=(selected w b:Int) := by rw [eq]
    rw [selected_cast,selected_cast] at castEq
    simp only [d,mul_sub,Finset.sum_sub_distrib]
    omega
  have z := sep d td sumZero
  funext i
  have h := z i
  cases ha : a i <;> cases hb : b i <;> simp [d,digit,ha,hb] at h ⊢

theorem positive_lower {n : Nat} (w : Fin n→Nat) (sep : separates (fun i=>(w i:Int))) :
    2^n≤(∑ i,w i)+1 := by
  let f : (Fin n→Bool)→Fin ((∑ i,w i)+1) := fun a=>⟨selected w a,Nat.lt_succ_of_le (selected_bound w a)⟩
  have inj : Function.Injective f := by
    intro a b eq
    apply positive_injective w sep
    exact congrArg Fin.val eq
  have h := Fintype.card_le_of_injective f inj
  simpa using h

def orientation (x : Int) : Int := if 0≤x then 1 else -1

theorem oriented (x : Int) : x*orientation x=(x.natAbs:Int) := by
  by_cases h : 0≤x
  · simp [orientation,h,Int.ofNat_natAbs_of_nonneg h]
  · rw [←Int.natAbs_neg x,Int.ofNat_natAbs_of_nonneg (by omega : 0≤ -x)]
    simp [orientation,h]

theorem magnitude_separation {n : Nat} (w : Fin n→Int) (sep : separates w) :
    separates (fun i=>(w i).natAbs) := by
  intro d td z
  let e : Fin n→Int := fun i=>orientation (w i)*d i
  have te : ternary e := by
    intro i
    rcases td i with h|h|h <;> by_cases s : 0≤w i <;> simp [e,orientation,h,s]
  have ze : (∑ i,w i*e i)=0 := by
    have eq : (∑ i,w i*e i)=∑ i,((w i).natAbs:Int)*d i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show e i=orientation (w i)*d i from rfl,←mul_assoc,oriented]
    exact eq.trans z
  have zero := sep e te ze
  intro i
  have h := zero i
  by_cases s : 0≤w i <;> simpa [e,orientation,s] using h

theorem arbitrary_sign_lower {n : Nat} (w : Fin n→Int) (sep : separates w) :
    2^n≤(∑ i,(w i).natAbs)+1 :=
  positive_lower (fun i=>(w i).natAbs) (magnitude_separation w sep)

/-- Each of the independent two-literal balance rows can attain the three
half-tallies -1, 0, 1. -/
def halfTally (p : Bool×Bool) : Int := digit p.1+digit p.2-1

def pairChoice (v : Int) : Bool×Bool :=
  if v=1 then (true,true) else if v= -1 then (false,false) else (true,false)

theorem half_tally_realized (v : Int) (h : v= -1∨v=0∨v=1) :
    halfTally (pairChoice v)=v := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

def correctPacking {n : Nat} (w : Fin n→Int) : Prop :=
  ∀ a : Fin n→Bool×Bool,(∑ i,w i*halfTally (a i))=0→∀ i,halfTally (a i)=0

theorem packing_separates {n : Nat} (w : Fin n→Int) (correct : correctPacking w) :
    separates w := by
  intro d td zero
  let choice := fun i=>pairChoice (d i)
  have eq (i : Fin n) : halfTally (choice i)=d i := half_tally_realized _ (td i)
  have packed : (∑ i,w i*halfTally (choice i))=0 := by
    simp only [eq,zero]
  intro i
  exact (eq i).symm.trans (correct choice packed i)

theorem independent_row_packing_lower {n : Nat} (w : Fin n→Int) (correct : correctPacking w) :
    2^n≤(∑ i,(w i).natAbs)+1 := arbitrary_sign_lower w (packing_separates w correct)

def literalPair (i : Nat) : Vertices := [(2*i,true),(2*i+1,true)]

theorem literal_pair_read (a : Nat→Bool) (i : Nat) :
    tally a (literalPair i)=2*halfTally (a (2*i),a (2*i+1)) := by
  cases h : a (2*i) <;> cases k : a (2*i+1) <;>
    simp [literalPair,tally,Cslib.Logic.PL.Literal.eval,halfTally,digit,h,k]

def assignment {n : Nat} (a : Fin n→Bool×Bool) (v : Nat) : Bool :=
  if h : v/2<n then
    if v%2=0 then (a ⟨v/2,h⟩).1 else (a ⟨v/2,h⟩).2
  else false

theorem assignment_pair {n : Nat} (a : Fin n→Bool×Bool) (i : Fin n) :
    (assignment a (2*i.val),assignment a (2*i.val+1))=a i := by
  have h0 : (2*i.val)/2=i.val := by omega
  have h1 : (2*i.val+1)/2=i.val := by omega
  have m0 : (2*i.val)%2=0 := by omega
  have m1 : (2*i.val+1)%2=1 := by omega
  simp [assignment,h0,h1,m0,m1,i.isLt]

def correctLiteralPacking {n : Nat} (w : Fin n→Int) : Prop :=
  ∀ a : Nat→Bool,(∑ i,w i*tally a (literalPair i.val))=0→∀ i : Fin n,tally a (literalPair i.val)=0

theorem literal_row_packing_lower {n : Nat} (w : Fin n→Int) (correct : correctLiteralPacking w) :
    2^n≤(∑ i,(w i).natAbs)+1 := by
  apply independent_row_packing_lower w
  intro a pack
  have reads (i : Fin n) : tally (assignment a) (literalPair i.val)=2*halfTally (a i) := by
    rw [literal_pair_read,assignment_pair]
  have zero : (∑ i,w i*tally (assignment a) (literalPair i.val))=0 := by
    calc
      _=∑ i,2*(w i*halfTally (a i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [reads]
        ring
      _=2*(∑ i,w i*halfTally (a i)) := by rw [Finset.mul_sum]
      _=0 := by rw [pack,mul_zero]
  intro i
  have h := correct (assignment a) zero i
  rw [reads] at h
  omega
#print axioms positive_lower
#print axioms arbitrary_sign_lower
#print axioms independent_row_packing_lower
#print axioms literal_row_packing_lower

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PackingLower
