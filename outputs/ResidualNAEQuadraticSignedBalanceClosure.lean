import ResidualNAEQuadraticSignedBalanceExchange

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def positions (rs : Balances) : Nat := (rs.map List.length).sum

def names (rs : Balances) : List Nat := rs.flatMap (List.map Prod.fst)

def pickFor (rs : Balances) (s : Vertices) : Option (Vertices×Vertices) :=
  ((rs.erase s).find? (fun r=>decide ((exchange r s).length<s.length))).map (fun r=>(s,r))

def pick (rs : Balances) : Option (Vertices×Vertices) := rs.findSome? (pickFor rs)

theorem pick_data {rs : Balances} {s r : Vertices} (h : pick rs=some (s,r)) :
    s∈rs ∧ r∈rs.erase s ∧ (exchange r s).length<s.length := by
  obtain ⟨target,tm,found⟩ := List.exists_of_findSome?_eq_some h
  unfold pickFor at found
  cases hit : (rs.erase target).find? (fun q=>decide ((exchange q target).length<target.length)) with
  | none => simp [hit] at found
  | some pivot =>
    have eq : target=s ∧ pivot=r := by simpa [hit] using found
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨tm,List.mem_of_find?_eq_some hit,of_decide_eq_true (List.find?_some (p:=fun q=>decide ((exchange q target).length<target.length)) hit)⟩

def step (rs : Balances) : Balances :=
  match pick rs with
  | none => rs
  | some (s,r) => exchange r s::rs.erase s

theorem rows_erase (rs : Balances) (s : Vertices) (h : s∈rs) :
    positions rs=s.length+positions (rs.erase s) := by
  have eq := ((List.perm_cons_erase h).map List.length).sum_eq
  exact eq

theorem step_exact (rs : Balances) (a : Nat→Bool) : HoldsBalances a (step rs)↔HoldsBalances a rs := by
  cases hit : pick rs with
  | none => simp [step,hit]
  | some sr =>
    obtain ⟨s,r⟩ := sr
    obtain ⟨sm,rm,_⟩ := pick_data hit
    have perm := List.perm_cons_erase sm
    have source : HoldsBalances a rs ↔ |tally a s|≤1 ∧ HoldsBalances a (rs.erase s) := by
      constructor
      · intro all
        exact ⟨all s sm,fun q qm=>all q (List.erase_subset qm)⟩
      · rintro ⟨hs,rest⟩ x xm
        rcases List.mem_cons.mp (perm.mem_iff.mp xm) with rfl | tail
        · exact hs
        · exact rest x tail
    rw [source]
    simp only [step,hit,HoldsBalances,List.forall_mem_cons]
    constructor
    · rintro ⟨new,rest⟩
      exact ⟨(exchange_exact a r s (rest r rm)).mp new,rest⟩
    · rintro ⟨old,rest⟩
      exact ⟨(exchange_exact a r s (rest r rm)).mpr old,rest⟩

theorem step_positions (rs : Balances) : positions (step rs)≤positions rs := by
  cases hit : pick rs with
  | none => simp [step,hit]
  | some sr =>
    obtain ⟨s,r⟩ := sr
    obtain ⟨sm,_,less⟩ := pick_data hit
    have eq := rows_erase rs s sm
    simp only [step,hit,positions,List.map_cons,List.sum_cons] at *
    omega

theorem step_moves {rs : Balances} (h : step rs≠rs) : positions (step rs)<positions rs := by
  cases hit : pick rs with
  | none => exact (h (by simp [step,hit])).elim
  | some sr =>
    obtain ⟨s,r⟩ := sr
    obtain ⟨sm,_,less⟩ := pick_data hit
    have eq := rows_erase rs s sm
    simp only [step,hit,positions,List.map_cons,List.sum_cons] at *
    omega

theorem step_length (rs : Balances) : (step rs).length=rs.length := by
  cases hit : pick rs with
  | none => simp [step,hit]
  | some sr =>
    obtain ⟨s,r⟩ := sr
    obtain ⟨sm,_,_⟩ := pick_data hit
    simpa [step,hit] using (List.perm_cons_erase sm).length_eq.symm

theorem step_names (rs : Balances) : names (step rs)⊆names rs := by
  cases hit : pick rs with
  | none => simp [step,hit]
  | some sr =>
    obtain ⟨s,r⟩ := sr
    obtain ⟨sm,rm,_⟩ := pick_data hit
    intro x hx
    simp only [step,hit,names,List.flatMap_cons,List.mem_append] at hx
    rcases hx with head | tail
    · rcases List.mem_append.mp (exchange_names r s head) with l | q
      · exact List.mem_flatMap.mpr ⟨s,sm,l⟩
      · exact List.mem_flatMap.mpr ⟨r,List.erase_subset rm,q⟩
    · obtain ⟨q,qm,xq⟩ := List.mem_flatMap.mp tail
      exact List.mem_flatMap.mpr ⟨q,List.erase_subset qm,xq⟩

def close (rs : Balances) : Balances := step^[positions rs] rs

theorem iterate_invariants (rs : Balances) (i : Nat) :
    positions (step^[i] rs)≤positions rs ∧ (step^[i] rs).length=rs.length ∧ names (step^[i] rs)⊆names rs := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(step_positions _).trans ih.1,(step_length _).trans ih.2.1,
      fun _ x=>ih.2.2 (step_names _ x)⟩

theorem close_exact (rs : Balances) (a : Nat→Bool) : HoldsBalances a (close rs)↔HoldsBalances a rs := by
  have inv (i : Nat) : HoldsBalances a (step^[i] rs)↔HoldsBalances a rs := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact _ a).trans ih
  exact inv _

theorem close_fixed (rs : Balances) : step (close rs)=close rs := by
  have stop (rs : Balances) (i : Nat) (enough : positions rs ≤ i) :
      step (step^[i] rs)=step^[i] rs := by
    induction i generalizing rs with
    | zero =>
      simp only [Function.iterate_zero_apply]
      by_contra h
      have less := step_moves h
      omega
    | succ i ih =>
      by_cases h : step rs=rs
      · rwa [Function.iterate_fixed h]
      · have less := step_moves h
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stop rs _ le_rfl

theorem short_balance (a : Nat→Bool) (ls : Vertices) (h : ls.length≤1) : |tally a ls|≤1 := by
  rcases ls with _ | ⟨l,_ | ⟨q,qs⟩⟩
  · simp [tally]
  · rw [tally_cons]
    unfold sign
    split <;> norm_num [tally]
  · simp at h

def trim (rs : Balances) : Balances := rs.filter (fun r=>decide (1<r.length))

def reduce (rs : Balances) : Balances := trim (close (rs.map cancel))

theorem trim_exact (rs : Balances) (a : Nat→Bool) : HoldsBalances a (trim rs)↔HoldsBalances a rs := by
  constructor
  · intro all r rm
    by_cases h : 1<r.length
    · exact all r (List.mem_filter.mpr ⟨rm,decide_eq_true h⟩)
    · exact short_balance a r (by omega)
  · intro all r rm
    exact all r (List.mem_filter.mp rm).1

theorem reduce_exact (rs : Balances) (a : Nat→Bool) : HoldsBalances a (reduce rs)↔HoldsBalances a rs := by
  rw [reduce,trim_exact,close_exact]
  simp only [HoldsBalances,List.forall_mem_map,cancel_tally]

#print axioms step_exact
#print axioms step_moves
#print axioms close_fixed
#print axioms close_exact
#print axioms reduce_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange


