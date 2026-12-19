import ResidualNAEQuadraticSignedBalanceReach

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.JointReach

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight spinVal entryValue)
open CliqueBalance.Recover.Scaled (SumQuery SumFeasible decideSums decide_sums_exact decide_sums_covered decide_sums_poly)
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def base (s : Vertices) : Nat := s.length+2

def scope (r s : Vertices) : List Nat := ((r++s).map Prod.fst).dedup

def packedWeight (r s : Vertices) (v : Nat) : Int :=
  (base s:Int)*Gram.coefficient r v+Gram.coefficient s v

def packed (r s : Vertices) : Vector := (scope r s).map (fun v=>(v,packedWeight r s v))

theorem left_cover (r s : Vertices) : r.map Prod.fst⊆scope r s := by
  intro x hx
  exact List.mem_dedup.mpr (by rw [List.map_append]; exact List.mem_append_left _ hx)

theorem right_cover (r s : Vertices) : s.map Prod.fst⊆scope r s := by
  intro x hx
  exact List.mem_dedup.mpr (by rw [List.map_append]; exact List.mem_append_right _ hx)

theorem scope_nodup (r s : Vertices) : (scope r s).Nodup := List.nodup_dedup _

theorem packed_nodup (r s : Vertices) : ((packed r s).map Prod.fst).Nodup := by
  unfold packed
  simp only [List.map_map,Function.comp_def]
  change ((scope r s).map id).Nodup
  rw [List.map_id]
  exact scope_nodup r s

theorem packed_read (a : Nat→Bool) (r s : Vertices) :
    Gram.read a (packed r s)=(base s:Int)*tally a r+tally a s := by
  let ns := scope r s
  unfold Gram.read packed
  rw [List.map_map]
  change (ns.map (fun v=>packedWeight r s v*spinVal (a v))).sum=_
  have eq : (ns.map (fun v=>packedWeight r s v*spinVal (a v)))=
      (ns.map (fun v=>(base s:Int)*(Gram.coefficient r v*spinVal (a v))+
        Gram.coefficient s v*spinVal (a v))) := by
    apply List.map_congr_left
    intro v _
    unfold packedWeight
    ring
  rw [eq,List.sum_map_add,List.sum_map_mul_left]
  rw [Gram.coefficient_sum a r ns (scope_nodup r s) (left_cover r s),
    Gram.coefficient_sum a s ns (scope_nodup r s) (right_cover r s)]

def cap (r s : Vertices) : Nat := base s*r.length+s.length

theorem packed_bound (r s : Vertices) : (Reach.magnitudes (packed r s)).sum≤cap r s := by
  let ns := scope r s
  unfold Reach.magnitudes packed
  rw [List.map_map]
  change (ns.map (fun v=>(packedWeight r s v).natAbs)).sum≤_
  have h : (ns.map (fun v=>(packedWeight r s v).natAbs)).sum≤
      (ns.map (fun v=>base s*(Gram.coefficient r v).natAbs+(Gram.coefficient s v).natAbs)).sum := by
    apply List.sum_le_sum
    intro v _
    have := Int.natAbs_add_le ((base s:Int)*Gram.coefficient r v) (Gram.coefficient s v)
    simpa [packedWeight,Int.natAbs_mul] using this
  rw [List.sum_map_add,List.sum_map_mul_left] at h
  have lr := Reach.dense_abs_bound r ns (scope_nodup r s)
  have ls := Reach.dense_abs_bound s ns (scope_nodup r s)
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ lr) ls)

theorem tally_bound (a : Nat→Bool) (s : Vertices) :
    -(s.length:Int)≤tally a s ∧ tally a s≤(s.length:Int) := by
  have h := List.countP_le_length (l:=s) (p:=Literal.eval a)
  unfold tally
  omega

theorem packed_zero (a : Nat→Bool) (r s : Vertices)
    (h : |Gram.read a (packed r s)|≤1) : tally a r=0 := by
  rw [packed_read,abs_le] at h
  obtain ⟨lo,hi⟩ := tally_bound a s
  have bpos : 0≤(base s:Int) := by positivity
  have b : (base s:Int)=(s.length:Int)+2 := by simp [base]
  by_contra nz
  by_cases pos : 1≤tally a r
  · have mul := mul_le_mul_of_nonneg_left pos bpos
    rw [mul_one] at mul
    omega
  · have neg : tally a r≤ -1 := by omega
    have mul := mul_le_mul_of_nonneg_left neg bpos
    rw [mul_neg_one] at mul
    omega

theorem packed_exact (a : Nat→Bool) (r s : Vertices) (even : r.length%2=0) :
    (Gram.read a (packed r s))^2≤Gram.rowFloor s↔|tally a r|≤1 ∧ |tally a s|≤1 := by
  have floor : Gram.rowFloor s≤1 := by unfold Gram.rowFloor; omega
  constructor
  · intro h
    have low := (sq_le_one_iff_abs_le_one _).mp (h.trans floor)
    have zero := packed_zero a r s low
    rw [packed_read,zero,mul_zero,zero_add] at h
    exact ⟨by simp [zero],(Gram.row_square_exact a s).mp (le_antisymm h (Gram.square_lower a s))⟩
  · rintro ⟨first,second⟩
    rw [packed_read,even_zero a r even first,mul_zero,zero_add]
    exact ((Gram.row_square_exact a s).mpr second).le

def query (r s : Vertices) : SumQuery := (Reach.magnitudes (packed r s),Gram.rowFloor s)

def decidePacked (r s : Vertices) : Bool := (decideSums (query r s) (cap r s)).getD false

theorem decide_packed_exact (r s : Vertices) (even : r.length%2=0) :
    decidePacked r s=true↔∃ a : Nat→Bool,|tally a r|≤1 ∧ |tally a s|≤1 := by
  obtain ⟨ans,hit⟩ := decide_sums_covered (q:=query r s) (cap:=cap r s) (packed_bound r s)
  unfold decidePacked
  rw [hit]
  refine (decide_sums_exact hit).trans ?_
  rw [query,←Reach.vector_choices (packed r s) (packed_nodup r s)]
  exact exists_congr (fun a=>packed_exact a r s even)

def fresh (r s : Vertices) : Nat := ((r++s).map Prod.fst).sum+1

theorem fresh_absent (r s : Vertices) : fresh r s∉(r++s).map Prod.fst := by
  intro h
  have le := List.single_le_sum (fun n _=>Nat.zero_le n) _ h
  unfold fresh at le
  omega

def prepare (r s : Vertices) : Vertices :=
  if r.length%2=0 then r else (fresh r s,true)::r

theorem prepare_even (r s : Vertices) : (prepare r s).length%2=0 := by
  by_cases h : r.length%2=0
  · simp [prepare,h]
  · simp [prepare,h]
    omega

theorem update_tally (a : Nat→Bool) (x : Nat) (b : Bool) (r : Vertices)
    (absent : x∉r.map Prod.fst) : tally (Function.update a x b) r=tally a r := by
  induction r with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    rw [tally_cons,tally_cons,ih absent.2]
    unfold sign
    simp [Literal.eval,Function.update_of_ne (Ne.symm absent.1)]

theorem prepare_exact (r s : Vertices) :
    (∃ a : Nat→Bool,|tally a (prepare r s)|≤1 ∧ |tally a s|≤1)↔
      ∃ a : Nat→Bool,|tally a r|≤1 ∧ |tally a s|≤1 := by
  by_cases even : r.length%2=0
  · simp [prepare,even]
  · have freshR : fresh r s∉r.map Prod.fst := fun h=>fresh_absent r s (by rw [List.map_append]; exact List.mem_append_left _ h)
    have freshS : fresh r s∉s.map Prod.fst := fun h=>fresh_absent r s (by rw [List.map_append]; exact List.mem_append_right _ h)
    constructor
    · rintro ⟨a,first,second⟩
      have zero := even_zero a _ (prepare_even r s) first
      rw [prepare,ite_eq_right even,tally_cons] at zero
      refine ⟨a,?_,second⟩
      have eq : sign a (fresh r s,true)=(if a (fresh r s) then 1 else -1) := by rfl
      rw [eq] at zero
      rw [abs_le]
      cases h : a (fresh r s) <;> simp [h] at zero <;> omega
    · rintro ⟨a,first,second⟩
      have odd : r.length%2=1 := by omega
      have value : tally a r=1∨tally a r= -1 := by
        rw [abs_le] at first
        unfold tally at *
        omega
      let b := decide (tally a r= -1)
      let out := Function.update a (fresh r s) b
      refine ⟨out,?_,?_⟩
      · rw [prepare,ite_eq_right even,tally_cons]
        have old := update_tally a (fresh r s) b r freshR
        change |sign out (fresh r s,true)+tally out r|≤1
        rw [show tally out r=tally a r from old]
        rcases value with h|h
        · simp [sign,Literal.eval,out,b,h]
        · simp [sign,Literal.eval,out,b,h]
      · exact (update_tally a (fresh r s) b s freshS).symm ▸ second

def decideJoint (r s : Vertices) : Bool := decidePacked (prepare r s) s

theorem decide_joint_exact (r s : Vertices) :
    decideJoint r s=true↔∃ a : Nat→Bool,|tally a r|≤1 ∧ |tally a s|≤1 :=
  (decide_packed_exact _ _ (prepare_even r s)).trans (prepare_exact r s)

#print axioms packed_read
#print axioms packed_bound
#print axioms packed_exact
#print axioms prepare_exact
#print axioms decide_joint_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.JointReach
