import ResidualCyclicWindowScheduleSignedNAE
import ResidualCyclicWindowSchedulePaddingConnectivity

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleSignedNAE

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open BalancedSplit (phase locate)
open SchedulePadding (Contact NearContacts single_phase_of_contacts no_balanced_of_contacts removeTautologies)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 9000000

private theorem pair_row {flip : Bool} {i : Nat} {c : Clause Nat} (hc : c ∈ pair flip i) :
    ∃ b, c = row flip b i := by
  rcases (show c = row flip true i ∨ c = row flip false i by simpa [pair] using hc) with h | h
  · exact ⟨true,h⟩
  · exact ⟨false,h⟩

private theorem row_identity {i j : Nat} {f g b c : Bool} (same : row f b i = row g c j) :
    i = j ∧ f = g ∧ b = c := by
  have begin := congrArg (fun r : Clause Nat => (r.headD (0,false)).1) same
  change i = j at begin
  subst j
  have polar := congrArg (fun r : Clause Nat => r.map Prod.snd) same
  have slots :
      (i%3=0 ∧ (i+1)%3=1 ∧ (i+2)%3=2) ∨
      (i%3=1 ∧ (i+1)%3=2 ∧ (i+2)%3=0) ∨
      (i%3=2 ∧ (i+1)%3=0 ∧ (i+2)%3=1) := by omega
  rcases slots with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ <;>
    cases f <;> cases g <;> cases b <;> cases c <;>
    simp [row,names3,sign,h0,h1,h2] at polar ⊢

theorem sweep_nodup (flip : Bool) (n : Nat) : (sweep flip n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨?_,?_⟩
  · intro i _
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_singleton _⟩
    intro h
    have eq := List.mem_singleton.mp h
    exact Bool.noConfusion (row_identity eq).2.2
  · apply List.nodup_range.imp
    intro i j different
    apply List.disjoint_left.mpr
    intro c hi hj
    obtain ⟨a,ha⟩ := pair_row hi
    obtain ⟨b,hb⟩ := pair_row hj
    exact different (row_identity (ha.symm.trans hb)).1

theorem family_nodup (k : Nat) : (family k).Nodup := by
  refine List.nodup_append.mpr ⟨sweep_nodup _ _,sweep_nodup _ _,?_⟩
  intro r hr s hs same
  obtain ⟨i,a,_,ra⟩ := sweep_row hr
  obtain ⟨j,b,_,rb⟩ := sweep_row hs
  exact Bool.false_ne_true (row_identity (ra.symm.trans (same.trans rb))).2.1

theorem row_no_tautology (flip b : Bool) (i : Nat) : tautology (row flip b i) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro h
  obtain ⟨l,used,opposite⟩ := List.any_eq_true.mp h
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
  obtain ⟨w,_,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp opposite)
  have same : w = v := by simpa [PropagationRepair.opposite] using congrArg Prod.fst eq
  subst w
  have contradiction := congrArg Prod.snd eq
  cases value : sign flip b v <;> simp [PropagationRepair.opposite,value] at contradiction

theorem family_clean (k : Nat) : removeTautologies (family k) = family k ∧ (family k).dedup = family k := by
  refine ⟨List.filter_eq_self.mpr ?_,List.dedup_eq_self.mpr (family_nodup k)⟩
  intro c hc
  obtain ⟨i,flip,b,_,rfl⟩ := family_row hc
  simp [row_no_tautology]

private theorem plain_letter {x i : Nat} (lo : i≤x) (hi : x ≤ i+2) (b : Bool) :
    (x,b) ∈ row false b i := by simpa [sign] using letter_mem lo hi false b

theorem both_polarities {k v : Nat} (enough : 2 ≤ k) (used : v ∈ (family k).vars) (b : Bool) :
    ∃ c ∈ family k, (v,b) ∈ c := by
  let i := min v (3*k-3)
  have below := (family_vars enough v).mp used
  exact ⟨row false b i,List.mem_append_left _ (row_mem (by omega) _ _),plain_letter (by omega) (by omega) _⟩

private theorem close_in_triple {n x y : Nat} (enough : 3 ≤ n) (lt : x<y) (near : y ≤ x+2)
    (last : y<n) : ∃ i, i+2<n ∧ i ≤ x ∧ x ≤ i+2 ∧ i ≤ y ∧ y ≤ i+2 := by
  exact ⟨min x (n-3),by omega,by omega,by omega,by omega,by omega⟩

theorem family_phase {k : Nat} (enough : 2 ≤ k) : phase (family k) = some [family k] := by
  apply single_phase_of_contacts (n := 3*k) (by omega) (fun z hz => (family_vars enough z).mp hz) _
    ⟨independent (fun _ => false),family_model _⟩
  intro x y lt near last _ _
  obtain ⟨i,hi,hx,hx',hy,hy'⟩ := close_in_triple (by omega) lt near last
  exact ⟨row false true i,List.mem_append_left _ (row_mem hi _ _),true,true,plain_letter hx hx' _,plain_letter hy hy' _⟩

private theorem cofactor_contacts {k : Nat} (enough : 2 ≤ k) (p : Nat) (b : Bool) :
    NearContacts (3*k) p ((family k).restrict p b) := by
  intro x y lt near last hx hy
  obtain ⟨i,hi,hx0,hx1,hy0,hy1⟩ := close_in_triple (by omega) lt near last
  let c := row false (!b) i
  let cut := c.filter (· ≠ (p,!b))
  have original : c ∈ family k := List.mem_append_left _ (row_mem hi _ _)
  have notSat : (p,b) ∉ c := by
    intro h
    obtain ⟨v,_,eq⟩ := List.mem_map.mp h
    have bit : !b = b := by simpa [sign] using congrArg Prod.snd eq
    cases b <;> contradiction
  have inserted : cut ∈ (family k).restrict p b := CNF.mem_restrict.mpr ⟨c,original,notSat,rfl⟩
  refine ⟨cut,inserted,!b,!b,List.mem_filter.mpr ⟨plain_letter hx0 hx1 _,?_⟩,
    List.mem_filter.mpr ⟨plain_letter hy0 hy1 _,?_⟩⟩
  · exact decide_eq_true (fun h => hx (congrArg Prod.fst h))
  · exact decide_eq_true (fun h => hy (congrArg Prod.fst h))

theorem no_balanced_pivot {k : Nat} (enough : 2 ≤ k) : locate (family k) = none := by
  apply no_balanced_of_contacts (n := 3*k) (by omega) (fun z hz => (family_vars enough z).mp hz)
    (family_numVars enough)
  intro p _
  let a := independent (k := k) (fun _ => false)
  exact ⟨a p,(CNF.satisfiable_restrict_iff _ _ _).mpr ⟨a,rfl,family_model _⟩,
    cofactor_contacts enough _ _⟩

#print axioms family_nodup
#print axioms family_clean
#print axioms both_polarities
#print axioms family_phase
#print axioms no_balanced_pivot

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleSignedNAE
