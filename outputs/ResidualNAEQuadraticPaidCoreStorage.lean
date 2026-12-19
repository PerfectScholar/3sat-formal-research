import ResidualNAEQuadraticPaidCoreTrace
import ResidualNAEQuadraticParityCoreStorage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore

open Cslib.Complexity Turing.MultiTapeTM
open ParityCore (Capacities encPin encPins encCapacity encCapacities encAccount tick)

set_option maxHeartbeats 1650000

abbrev encTicket := encPair encNat encPins
abbrev encTrail := encList encTicket
abbrev encRecorded := encPair encAccount encTrail

private theorem pin_projection (cs : Capacities) :
    (encPins (cs.map Prod.fst)).length ≤ (encCapacities cs).length := by
  induction cs with
  | nil => rfl
  | cons r cs ih =>
    change (encList encPin (r.1 :: cs.map Prod.fst)).length ≤ (encList encCapacity (r::cs)).length
    rw [length_encList,length_encList]
    simp only [List.map_cons,List.sum_cons]
    rw [← length_encList,← length_encList]
    have head : (encPin r.1).length ≤ (encCapacity r).length := length_le_encPair_left encPin encNat r
    change (encList encPin (cs.map Prod.fst)).length ≤ (encList encCapacity cs).length at ih
    change 2*(encPin r.1).length+1+(encList encPin (cs.map Prod.fst)).length ≤
      2*(encCapacity r).length+1+(encList encCapacity cs).length
    omega

theorem quote_size {cs : Capacities} {t : Ticket} (h : quote cs = some t) :
    (encTicket t).length ≤ 3*(encCapacities cs).length+1 := by
  obtain ⟨shape,price,inconsistent⟩ := quote_data h
  have sub : t.2 ⊆ cs.map Prod.fst := by rw [shape]; exact ParityCore.core_subset _
  obtain ⟨⟨r,hr,_,eq⟩,_⟩ := ParityCore.selected_min sub inconsistent
  have capWidth : (encCapacity r).length ≤ (encCapacities cs).length :=
    SizedListEncoding.length_elem_le cs r hr
  have width : (encNat t.1).length ≤ (encCapacities cs).length := by
    rw [price,← eq]
    exact (length_le_encPair_right encPin encNat r).trans capWidth
  have equationWidth : (encPins t.2).length ≤ (encCapacities cs).length := by
    rw [shape]
    exact (ParityCore.list_encoding_le encPin (ParityCore.core_sublist _)).trans (pin_projection cs)
  rw [length_encPair]
  change 2*(encNat t.1).length+1+(encPins t.2).length ≤ _
  omega

def recordedCap (n : Nat) : Nat := 2*ParityCore.storageCap n+1+n*(6*n+3)

theorem recordedCap_poly : PolyBounded (fun cs : Capacities => (encCapacities cs).length)
    (fun cs => recordedCap (encCapacities cs).length) := by
  have n : PolyBounded (fun cs : Capacities => (encCapacities cs).length)
      (fun cs => (encCapacities cs).length) := .self
  have account := ((PolyBounded.const 2).mul ParityCore.storage_poly).add (.const 1)
  exact account.add (n.mul (((PolyBounded.const 6).mul n).add (.const 3)))

theorem record_storage (cs : Capacities) (i : Nat) (hi : i ≤ cs.length) :
    (encRecorded (next^[i] ((0,cs),[]))).length ≤ recordedCap (encCapacities cs).length := by
  let start : Recorded := ((0,cs),[])
  let n := (encCapacities cs).length
  have rowLen (j : Nat) : (encCapacities (next^[j] start).1.2).length ≤ n := by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',next_account]
      exact (ParityCore.tick_encoding_le _).trans ih
  have trailLen (j : Nat) : (encTrail (next^[j] start).2).length ≤ j*(6*n+3) := by
    induction j with
    | zero => simp [start]
    | succ j ih =>
      rw [Function.iterate_succ_apply',Nat.succ_mul]
      let prior := next^[j] start
      change (encTrail (next prior).2).length ≤ _
      cases eq : quote prior.1.2 with
      | none =>
        have same : next prior = prior := by simp [next,eq]
        rw [same]
        exact ih.trans (Nat.le_add_right ..)
      | some t =>
        have traced : next prior = (post prior.1 t,t::prior.2) := by simp [next,eq]
        have size : (encTicket t).length ≤ 3*n+1 := by
          have bound := quote_size eq
          have le : (encCapacities prior.1.2).length ≤ n := rowLen j
          omega
        have earlier : (encTrail prior.2).length ≤ j*(6*n+3) := ih
        rw [traced,length_encList]
        simp only [List.map_cons,List.sum_cons]
        rw [← length_encList]
        change 2*(encTicket t).length+1+(encTrail prior.2).length ≤ _
        omega
  have count : cs.length ≤ n := SizedListEncoding.length_le (encA := ParityCore.encCapacity)
    (encL := encCapacities) cs
  have boundTrail := (trailLen i).trans (Nat.mul_le_mul_right _ (hi.trans count))
  have boundAccount : (encAccount (next^[i] start).1).length ≤ ParityCore.storageCap n := by
    rw [iterate_account]
    exact ParityCore.storage_reachable cs i
  change (encRecorded (next^[i] start)).length ≤ recordedCap n
  rw [length_encPair,recordedCap]
  change 2*(encAccount (next^[i] start).1).length+1+(encTrail (next^[i] start).2).length ≤ _
  omega

#print axioms quote_size
#print axioms record_storage

end CanonicalResidual.NAE.QuadraticStar.Batch.PaidCore
