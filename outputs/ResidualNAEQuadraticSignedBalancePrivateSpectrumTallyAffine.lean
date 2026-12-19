import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyBankClosureRun
import ResidualNAEQuadraticSignedBalanceWidePortParityBank

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine

open Cslib.Logic.PL Cslib.Complexity
open Gram (Vector Weight)
open Direction (TallyRow TallyRows TallyState)
open TallyBank (ValidState)
open WidePortObstruction.ParityRow (target)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000

def parityCore (v : Vector) : Vertices :=
  (v.filter fun p=>decide (p.2%2=1)).map fun p=>(p.1,true)

theorem truth_parity (v : Vector) (a : Nat→Bool) :
    PrimitiveModFour.truthSum a v%2=((parityCore v).countP (Literal.eval a):Int)%2 := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    change (p.2*PrimitiveModFour.truth (a p.1)+PrimitiveModFour.truthSum a ps)%2=_
    by_cases odd : p.2%2=1
    · have shape : parityCore (p::ps)=(p.1,true)::parityCore ps := by simp [parityCore,odd]
      rw [shape]
      cases b : a p.1 <;> simp [PrimitiveModFour.truth,b,Literal.eval] <;> omega
    · have shape : parityCore (p::ps)=parityCore ps := by simp [parityCore,odd]
      rw [shape]
      cases b : a p.1 <;> simp [PrimitiveModFour.truth] <;> omega

def residue (v : Vector) (b : Bool) (z : Int) : Bool :=
  (z+PrimitiveModFour.weightSum v)%4==2*(target b:Int)

def equation (v : Vector) (b : Bool) : Eqn := WidePortObstruction.ParityRow.Bank.equation (parityCore v,b)

theorem residue_exact (v : Vector) (b : Bool) (a : Nat→Bool) :
    residue v b (Gram.read a v)=true↔(equation v b).Holds a := by
  unfold residue equation
  rw [beq_iff_eq,WidePortObstruction.ParityRow.Bank.equation_exact,PrimitiveModFour.read_split]
  change (2*PrimitiveModFour.truthSum a v-PrimitiveModFour.weightSum v+PrimitiveModFour.weightSum v)%4=2*(target b:Int)↔
    (parityCore v).countP (Literal.eval a)%2=target b
  have h := truth_parity v a
  have ht : target b≤1 := by cases b <;> decide
  omega

def matchParity (cap : Nat) (r : TallyRow) (b : Bool) : Bool :=
  (TallyProject.reachable cap r.1).all fun z=>r.2.contains z==residue r.1 b z

theorem parity_exact (cap : Nat) (r : TallyRow) (b : Bool) (valid : TallyProject.Valid cap r)
    (accepted : matchParity cap r b=true) (a : Nat→Bool) : Direction.Holds a r↔(equation r.1 b).Holds a := by
  have live := (TallyProject.reachable_exact cap r.1 valid.1 valid.2 _).mpr ⟨a,rfl⟩
  have eq : r.2.contains (Gram.read a r.1)=residue r.1 b (Gram.read a r.1) :=
    beq_iff_eq.mp (List.all_eq_true.mp accepted _ live)
  unfold Direction.Holds
  rw [←List.contains_iff_mem,eq,residue_exact]

def classify (cap : Nat) (r : TallyRow) : Option Eqn :=
  if matchParity cap r false then some (equation r.1 false)
  else if matchParity cap r true then some (equation r.1 true) else none

theorem classify_exact (cap : Nat) (r : TallyRow) (e : Eqn) (valid : TallyProject.Valid cap r)
    (hit : classify cap r=some e) (a : Nat→Bool) : Direction.Holds a r↔e.Holds a := by
  by_cases first : matchParity cap r false=true
  · have eq : equation r.1 false=e := by simpa [classify,first] using hit
    exact eq ▸ parity_exact cap r false valid first a
  · by_cases second : matchParity cap r true=true
    · have eq : equation r.1 true=e := by simpa [classify,first,second] using hit
      exact eq ▸ parity_exact cap r true valid second a
    · simp [classify,first,second] at hit

def known (cap : Nat) (rs : TallyRows) : Equations := rs.filterMap (classify cap)
def kept (cap : Nat) (rs : TallyRows) : TallyRows := rs.filter fun r=>(classify cap r).isNone
def reduce (cap : Nat) (s : TallyState) : TallyState := (s.1++known cap s.2,kept cap s.2)

theorem reduce_exact (cap : Nat) (s : TallyState) (valid : ValidState cap s) (a : Nat→Bool) :
    Direction.Models (reduce cap s) a↔Direction.Models s a := by
  constructor
  · intro fit
    refine ⟨fun e em=>fit.1 e (List.mem_append_left _ em),?_⟩
    intro r rm
    cases cls : classify cap r with
    | none => exact fit.2 r (List.mem_filter.mpr ⟨rm,by simp [cls]⟩)
    | some e =>
      have knownHit : e∈known cap s.2 := List.mem_filterMap.mpr ⟨r,rm,cls⟩
      exact (classify_exact cap r e (valid r rm) cls a).mpr (fit.1 e (List.mem_append_right _ knownHit))
  · intro fit
    refine ⟨?_,?_⟩
    · intro e em
      rcases List.mem_append.mp em with old|new
      · exact fit.1 e old
      · obtain ⟨r,rm,cls⟩ := List.mem_filterMap.mp new
        exact (classify_exact cap r e (valid r rm) cls a).mp (fit.2 r rm)
    · intro r rm
      exact fit.2 r (List.mem_filter.mp rm).1

theorem reduce_valid (cap : Nat) (s : TallyState) (valid : ValidState cap s) : ValidState cap (reduce cap s) :=
  fun r rm=>valid r (List.mem_filter.mp rm).1

def decideAffine (s : TallyState) : Option Bool :=
  if XORSAT.solve s.1 then if s.2.isEmpty then some true else none else some false

theorem decide_affine_exact (s : TallyState) (b : Bool) (hit : decideAffine s=some b) :
    b=true↔∃ a,Direction.Models s a := by
  cases h : XORSAT.solve s.1 with
  | false =>
    have bf : b=false := by simpa [decideAffine,h] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,fit⟩
    have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,fit.1⟩
    rw [h] at yes
    contradiction
  | true =>
    cases empty : s.2.isEmpty with
    | false => simp [decideAffine,h,empty] at hit
    | true =>
      have bt : b=true := by simpa [decideAffine,h,empty] using hit.symm
      subst b
      simp only [true_iff]
      obtain ⟨a,linear⟩ := (XORSAT.solve_eq_true_iff _).mp h
      exact ⟨a,linear,fun r rm=>by rw [List.isEmpty_iff.mp empty] at rm; contradiction⟩

def solve (cap : Nat) (s : TallyState) : Option Bool := decideAffine (reduce cap s)

theorem solve_exact (cap : Nat) (s : TallyState) (b : Bool) (valid : ValidState cap s) (hit : solve cap s=some b) :
    b=true↔∃ a,Direction.Models s a := (decide_affine_exact _ b hit).trans (exists_congr (reduce_exact cap s valid))

#print axioms truth_parity
#print axioms residue_exact
#print axioms classify_exact
#print axioms reduce_exact
#print axioms solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine
