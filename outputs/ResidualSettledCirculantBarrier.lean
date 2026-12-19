import ResidualSettledCirculantConnectivity
import ResidualSettledCirculantLeaf
import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarkyNative

namespace CanonicalResidual.SettledCutBarriers

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CanonicalResidual.NAE.LowOccurrence.PrefixAutarky (pairRows pair_rows_poly)
open OrdinaryBalancedBackdoor (packet size separate)
open OrdinaryBalancedPairBackdoor (planBoards share_covers)
open OrdinarySettledBackdoor (settledSection firstSide secondSide onePlan twoPlan chooseOne choosePair choosePlan)
open ParityElimination.WidthTwo.IsolatedTriangles (settleSource)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.BalancedSections (boards meet)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem root_false_single {n v : Nat} (wide : 6 < n) :
    firstSide (packet (circulant n)) v false = some [packet (cofactor n [v])] := by
  change separate (settleSource ((cofactor n []).restrict v false)) = _
  rw [cofactor_restrict_false,cofactor_fixed wide (by simp),cofactor_single_packet wide (by simp)]

theorem root_false_pair {n u v : Nat} (wide : 6 < n) :
    secondSide (packet (circulant n)) u v false false = some [packet (cofactor n [v,u])] := by
  change separate (settleSource (((cofactor n []).restrict u false).restrict v false)) = _
  rw [cofactor_restrict_false,cofactor_restrict_false,cofactor_fixed wide (by simp),
    cofactor_single_packet wide (by simp)]

theorem root_no_single {n : Nat} (large : 14 ≤ n) : chooseOne (packet (circulant n)) = none := by
  have wide : 6 < n := by omega
  cases trial : chooseOne (packet (circulant n)) with
  | none => rfl
  | some v =>
    let b := packet (cofactor n [v])
    have side : b ∈ boards (firstSide (packet (circulant n)) v false) := by
      rw [root_false_single wide]
      exact List.mem_cons_self
    have planned : b ∈ planBoards (onePlan (packet (circulant n)) v) := share_covers.mpr (.inl side)
    have half := (OrdinarySettledBackdoor.chooseOne_spec trial).2 b planned
    have root : size (packet (circulant n)) = n := root_count n
    have child : n-1 ≤ size b := cofactor_count n [v]
    omega

theorem root_no_pair {n : Nat} (large : 14 ≤ n) : choosePair (packet (circulant n)) = none := by
  have wide : 6 < n := by omega
  cases trial : choosePair (packet (circulant n)) with
  | none => rfl
  | some e =>
    let b := packet (cofactor n [e.2,e.1])
    have side : b ∈ boards (secondSide (packet (circulant n)) e.1 e.2 false false) := by
      rw [root_false_pair wide]
      exact List.mem_cons_self
    have planned : b ∈ planBoards (twoPlan (packet (circulant n)) e) :=
      List.mem_append_left _ (share_covers.mpr (.inl side))
    have half := (OrdinarySettledBackdoor.choosePair_spec trial).2.2.2 b planned
    have root : size (packet (circulant n)) = n := root_count n
    have child : n-2 ≤ size b := cofactor_count n [e.2,e.1]
    omega

theorem root_undecided {n : Nat} (large : 14 ≤ n) : OrdinarySettledBackdoor.run (circulant n) = none := by
  have wide : 6 < n := by omega
  have initial : settledSection (circulant n) = some [packet (circulant n)] := by
    change separate (settleSource (cofactor n [])) = some [packet (cofactor n [])]
    rw [cofactor_fixed wide (by simp),cofactor_single_packet wide (by simp)]
  have noPlan : choosePlan (packet (circulant n)) = none := by
    simp [choosePlan,root_no_single large,root_no_pair large]
  rw [OrdinarySettledBackdoor.run_spec,initial,root_count]
  change meet (some true) (OrdinarySettledBackdoor.spec (n+1) (packet (circulant n))) = none
  simp only [OrdinarySettledBackdoor.spec,root_leaf_none large,Option.orElse_none,noPlan,Option.elim_none]
  rfl

theorem even_circulant_barrier {n : Nat} (large : 14 ≤ n) (even : n%2 = 0) :
    OrdinarySettledBackdoor.run (circulant n) = none ∧ (circulant n).Satisfiable :=
  ⟨root_undecided large,root_sat even⟩

def prefixProbe (f : Formula) : Option Bool :=
  if TwoSAT.solve (pairRows f) then some true else none

private theorem prefix_binary (f : Formula) : ∀ r ∈ pairRows f,r.length ≤ 2 := by
  intro r hr
  obtain ⟨src,_,rfl⟩ := List.mem_map.mp hr
  simp

theorem prefixProbe_sound {f : Formula} {b : Bool} (accepted : prefixProbe f = some b) :
    b = true ∧ f.Satisfiable := by
  unfold prefixProbe at accepted
  split at accepted
  · rename_i solved
    obtain ⟨model,good⟩ := (CanonicalResidual.PhaseEnvelopes.twoSAT_correct (prefix_binary f)).mp solved
    refine ⟨(Option.some.inj accepted).symm,⟨model,(CNF.eval_eq_true_iff ..).mpr ?_⟩⟩
    intro row present
    have holds := (CNF.eval_eq_true_iff ..).mp good (row.take 2) (List.mem_map_of_mem present)
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp holds
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(List.take_sublist 2 row).subset hl,hit⟩
  · cases accepted

theorem prefixProbe_poly : ComputableInPolyTime prefixProbe encCNF (encOption encBool) :=
  (TwoSAT.computableInPolyTime_solve.comp pair_rows_poly).ite (const (some true)) (const none)

theorem even_circulant_prefix {n : Nat} (even : n%2 = 0) : prefixProbe (circulant n) = some true := by
  let f := circulant n
  let a (v : Nat) := v % 2 == 0
  have hit : (pairRows f).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro out used
    obtain ⟨r,here,rfl⟩ := List.mem_map.mp used
    have pair (b : Bool) (i : Nat) (hi : i < n) :
        (signed b (span n i)).take 2 = [(i,b),((i+1)%n,b)] := by
      simp [signed,span,offsets,Nat.mod_eq_of_lt hi]
    have adjacent (i : Nat) : i % 2 ≠ ((i+1)%n)%2 := by
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero even)]
      omega
    have satisfies (b : Bool) (i : Nat) (hi : i < n) :
        Clause.eval a (List.take 2 (signed b (span n i))) = true := by
      rw [pair b i hi]
      apply (Clause.eval_eq_true_iff ..).mpr
      by_cases head : a i = b
      · exact ⟨_,List.mem_cons_self,head⟩
      · have next : a ((i+1)%n) = b := by
          have different := adjacent i
          cases b <;> simp [a] at head ⊢ <;> omega
        exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,next⟩
    rcases cofactor_rows here with ⟨i,hi,rfl⟩ | ⟨i,hi,_,rfl⟩
    · simpa [trim] using satisfies true i hi
    · exact satisfies false i hi
  have good := (CanonicalResidual.PhaseEnvelopes.twoSAT_correct (prefix_binary f)).mpr ⟨a,hit⟩
  exact ite_eq_left good

#print axioms root_false_single
#print axioms root_false_pair
#print axioms root_no_single
#print axioms root_no_pair
#print axioms even_circulant_barrier
#print axioms prefixProbe_sound
#print axioms prefixProbe_poly
#print axioms even_circulant_prefix

end CanonicalResidual.SettledCutBarriers
