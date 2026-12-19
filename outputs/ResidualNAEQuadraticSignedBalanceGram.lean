import ResidualNAEQuadraticSignedBalanceModFour
import ResidualNAEQuadraticCliqueSymmetricPairCountAlgebra
import ResidualNAEQuadraticSignedBalanceAffineFeedbackDirect

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Gram

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open Feedback (State Models)
open Iteration (Feasible evalInteger evalInteger_exact)
open CliqueBalance (pairs)
open CliqueBalance.SymmetricPair.ClassCounts (pairSum pair_square_int)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations pins_hold)
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

abbrev Weight := Nat×Int
abbrev Vector := List Weight

def spinVal (b : Bool) : Int := if b then 1 else -1

def coefficient (r : Vertices) (v : Nat) : Int :=
  (ModFour.positive r v:Int)-(ModFour.negative r v:Int)

def signedCoefficient (l : Vertex) (v : Nat) : Int :=
  if l.1=v then (if l.2 then 1 else -1) else 0

def vector (r : Vertices) : Vector :=
  ((r.map Prod.fst).dedup.map (fun v=>(v,coefficient r v))).filter (fun p=>p.2!=0)

def entryValue (a : Nat→Bool) (p : Weight) : Int := p.2*spinVal (a p.1)

def read (a : Nat→Bool) (v : Vector) : Int := (v.map (entryValue a)).sum

theorem coefficient_cons (l : Vertex) (r : Vertices) (v : Nat) :
    coefficient (l::r) v=signedCoefficient l v+coefficient r v := by
  rcases l with ⟨x,b⟩
  by_cases h : x=v <;> cases b <;>
    simp [coefficient,ModFour.positive,ModFour.negative,signedCoefficient,h] <;> ring

theorem sign_value (a : Nat→Bool) (l : Vertex) :
    sign a l=(if l.2 then 1 else -1)*spinVal (a l.1) := by
  rcases l with ⟨x,b⟩
  cases b <;> cases hx : a x <;> simp [sign,spinVal,Literal.eval,hx]

theorem single_column (a : Nat→Bool) (l : Vertex) (ns : List Nat) (nd : ns.Nodup) (inNames : l.1∈ns) :
    (ns.map (fun v=>signedCoefficient l v*spinVal (a v))).sum=sign a l := by
  have outside (xs : List Nat) (no : l.1∉xs) :
      (xs.map (fun v=>signedCoefficient l v*spinVal (a v))).sum=0 := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      have hd : l.1≠v := fun eq=>no (by simp [eq])
      have tail : l.1∉vs := fun h=>no (List.mem_cons_of_mem _ h)
      rw [List.map_cons,List.sum_cons,ih tail]
      simp [signedCoefficient,hd]
  induction ns with
  | nil => contradiction
  | cons v vs ih =>
    have ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp inNames with h | tail
    · have no : l.1∉vs := by rwa [h]
      rw [List.map_cons,List.sum_cons,outside vs no,add_zero,←h,sign_value]
      simp [signedCoefficient]
    · have hd : l.1≠v := fun eq=>fresh (eq ▸ tail)
      rw [List.map_cons,List.sum_cons,ih nd' tail]
      simp [signedCoefficient,hd]

theorem coefficient_sum (a : Nat→Bool) (r : Vertices) (ns : List Nat) (nd : ns.Nodup)
    (cover : r.map Prod.fst⊆ns) :
    (ns.map (fun v=>coefficient r v*spinVal (a v))).sum=tally a r := by
  induction r with
  | nil => simp [coefficient,ModFour.positive,ModFour.negative,tally]
  | cons l r ih =>
    have head : l.1∈ns := cover (List.mem_map_of_mem List.mem_cons_self)
    have tail : r.map Prod.fst⊆ns := fun _ h=>cover (List.mem_cons_of_mem _ h)
    simp only [coefficient_cons,add_mul,List.sum_map_add,tally_cons]
    rw [single_column a l ns nd head,ih tail]

theorem remove_zero (a : Nat→Bool) (v : Vector) :
    read a (v.filter (fun p=>p.2!=0))=read a v := by
  induction v with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.2=0
    · simp [read,entryValue,h] at ih ⊢
      exact ih
    · simp [read,entryValue,h] at ih ⊢
      rw [ih]

theorem vector_exact (a : Nat→Bool) (r : Vertices) : read a (vector r)=tally a r := by
  rw [vector,remove_zero,read,List.map_map]
  exact coefficient_sum a r _ (List.nodup_dedup _) (fun _ h=>List.mem_dedup.mpr h)

def weightedEdge (p : Weight×Weight) : Coupling :=
  (edge p.1.1 p.2.1,2*p.1.2*p.2.2)

def interactions (v : Vector) : List Coupling := (pairs v).map weightedEdge

def diagonal (v : Vector) : Int := (v.map (fun p=>p.2^2)).sum

theorem product_read (a : Nat→Bool) (p : Weight×Weight) :
    intSpin (a (weightedEdge p).1.1==a (weightedEdge p).1.2) (weightedEdge p).2=
      2*entryValue a p.1*entryValue a p.2 := by
  have hx : (a (edge p.1.1 p.2.1).1==a (edge p.1.1 p.2.1).2)=(a p.1.1==a p.2.1) := by
    unfold edge
    split <;> simp [Bool.beq_comm]
  change intSpin (a (edge p.1.1 p.2.1).1==a (edge p.1.1 p.2.1).2) (2*p.1.2*p.2.2)=_
  rw [hx]
  cases ha : a p.1.1 <;> cases hb : a p.2.1 <;>
    simp [entryValue,spinVal,intSpin,ha,hb]

theorem interactions_read (a : Nat→Bool) (v : Vector) :
    evalInteger (interactions v) a=2*pairSum (fun p q=>entryValue a p*entryValue a q) v := by
  unfold interactions evalInteger pairSum
  rw [List.map_map]
  change ((pairs v).map (fun p=>intSpin (a (weightedEdge p).1.1==a (weightedEdge p).1.2) (weightedEdge p).2)).sum=_
  simp only [product_read]
  rw [←List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro p _
  ring

theorem diagonal_read (a : Nat→Bool) (v : Vector) :
    diagonal v=(v.map (fun p=>(entryValue a p)^2)).sum := by
  unfold diagonal
  congr 1
  apply List.map_congr_left
  intro p _
  cases h : a p.1 <;> simp [entryValue,spinVal,h,pow_two]

theorem vector_square (a : Nat→Bool) (v : Vector) :
    evalInteger (interactions v) a+diagonal v=(read a v)^2 := by
  rw [interactions_read,diagonal_read a v,read]
  exact pair_square_int (entryValue a) v

def rowFloor (r : Vertices) : Int := ((r.length%2:Nat):Int)

theorem square_lower (a : Nat→Bool) (r : Vertices) : rowFloor r≤(tally a r)^2 := by
  by_cases h : r.length%2=0
  · simp [rowFloor,h,sq_nonneg]
  · have odd : r.length%2=1 := by omega
    have nonzero : tally a r≠0 := by unfold tally; omega
    have absOne : (1:Int)≤|tally a r| := by
      by_cases positive : 0≤tally a r
      · rw [abs_of_nonneg positive]
        omega
      · rw [abs_of_nonpos (by omega)]
        omega
    rw [rowFloor,odd]
    have := sq_le_sq' (by omega : -|tally a r|≤(1:Int)) absOne
    simpa [sq_abs] using this

theorem row_square_exact (a : Nat→Bool) (r : Vertices) :
    (tally a r)^2=rowFloor r↔|tally a r|≤1 := by
  have low := square_lower a r
  have floor : rowFloor r≤1 := by unfold rowFloor; omega
  constructor
  · intro eq
    have h : (tally a r)^2≤1 := by rw [eq]; exact floor
    exact (sq_le_one_iff_abs_le_one _).mp h
  · intro fit
    by_cases even : r.length%2=0
    · simp [rowFloor,even,even_zero a r even fit]
    · have odd : r.length%2=1 := by omega
      have upper := (sq_le_one_iff_abs_le_one _).mpr fit
      simp only [rowFloor,odd,Int.natCast_one] at low ⊢
      omega

def rows (s : State) : Balances := s.1.map ModFour.pinRow++s.2

theorem pin_exact (a : Nat→Bool) (p : Pin) :
    |tally a (ModFour.pinRow p)|≤1↔edgeBit a p.1=p.2 := by
  rcases p with ⟨⟨x,y⟩,b⟩
  cases b <;> cases hx : a x <;> cases hy : a y <;>
    simp [ModFour.pinRow,tally,Literal.eval,edgeBit,hx,hy]

theorem models_rows (s : State) (a : Nat→Bool) : HoldsBalances a (rows s)↔Models s a := by
  simp only [rows,HoldsBalances,List.forall_mem_append,List.forall_mem_map,pin_exact,Models,pins_hold]

def allEdges (rs : Balances) : List Coupling := rs.flatMap (fun r=>interactions (vector r))
def allDiag (rs : Balances) : Int := (rs.map (fun r=>diagonal (vector r))).sum
def floors (rs : Balances) : Int := (rs.map rowFloor).sum

def raw (s : State) : Energy :=
  let rs := rows s
  (floors rs-allDiag rs,allEdges rs)

def compile (s : State) : Energy := Budget.normalize (raw s)

theorem total_square (a : Nat→Bool) (rs : Balances) :
    evalInteger (allEdges rs) a+allDiag rs=(rs.map (fun r=>(tally a r)^2)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have head := vector_square a (vector r)
    rw [vector_exact] at head
    change evalInteger (interactions (vector r)++allEdges rs) a+
      (diagonal (vector r)+allDiag rs)=(tally a r)^2+(rs.map (fun r=>(tally a r)^2)).sum
    have append (xs ys : List Coupling) : evalInteger (xs++ys) a=evalInteger xs a+evalInteger ys a := by
      simp [evalInteger,List.map_append,List.sum_append]
    rw [append]
    omega

theorem total_lower (a : Nat→Bool) (rs : Balances) :
    floors rs≤(rs.map (fun r=>(tally a r)^2)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change rowFloor r+floors rs≤(tally a r)^2+(rs.map (fun r=>(tally a r)^2)).sum
    exact Int.add_le_add (square_lower a r) ih

theorem total_exact (a : Nat→Bool) (rs : Balances) :
    (rs.map (fun r=>(tally a r)^2)).sum≤floors rs↔HoldsBalances a rs := by
  induction rs with
  | nil => simp [floors,HoldsBalances]
  | cons r rs ih =>
    change (tally a r)^2+(rs.map (fun r=>(tally a r)^2)).sum≤rowFloor r+floors rs↔_
    simp only [HoldsBalances,List.forall_mem_cons]
    change _↔|tally a r|≤1 ∧ HoldsBalances a rs
    rw [←row_square_exact a r,←ih]
    have head := square_lower a r
    have tail := total_lower a rs
    omega

theorem raw_exact (s : State) : Feasible (raw s)↔∃ a,Models s a := by
  apply exists_congr
  intro a
  have square := total_square a (rows s)
  change energyCost a (allEdges (rows s))≤((floors (rows s)-allDiag (rows s):Int):ℚ)↔Models s a
  rw [←evalInteger_exact]
  rw [←models_rows,←total_exact]
  exact_mod_cast (show evalInteger (allEdges (rows s)) a≤floors (rows s)-allDiag (rows s)↔
    ((rows s).map (fun r=>(tally a r)^2)).sum≤floors (rows s) by omega)

theorem compile_exact (s : State) : Feasible (compile s)↔∃ a,Models s a :=
  (exists_congr (fun a=>Budget.normalize_exact a (raw s))).trans (raw_exact s)

#print axioms vector_exact
#print axioms vector_square
#print axioms row_square_exact
#print axioms total_exact
#print axioms compile_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Gram


