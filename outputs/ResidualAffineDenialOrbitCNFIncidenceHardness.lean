import ResidualAffineDenialOrbitCNFIncidence
import AutarkyPadding

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.CNFIncidence

open Cslib.Logic.PL Cslib.Complexity DistinctSupports
open AffineCoverSlackHull.Closure.Padding (query query_sat query_poly)
open ScopePadding
open Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

private def offset (k v : Nat) : Nat := if v = 0 ∨ 4*k < v then 0 else 4*k

private def tester (k v i : Nat) : Clause Nat :=
  [(v,decide (k ≤ i)),(offset k v+i+1,true),(offset k v+(2*k+i)+1,true)]

private theorem tester_present {k v i : Nat} {f : CNF Nat} (used : v ∈ (autarkyPad k f).vars)
    (low : i < 2*k) : tester k v i ∈ autarkyPad k f :=
  autarkyPad_test_row k f used low

private theorem tester_support (k v i : Nat) :
    support (tester k v i) = {v, offset k v+i+1, offset k v+(2*k+i)+1} := by
  simp only [tester,support_triple]

private theorem normalized_support {c e : Clause Nat} (same : normalized c = normalized e) :
    support c = support e := by
  ext v
  have source (d : Clause Nat) :
      v ∈ support d ↔ ∃ r ∈ normalized d,r.vars = [v] := by
    rw [support_mem]
    constructor
    · rintro ⟨l,hl,rfl⟩
      exact ⟨_,normalized_mem.mpr ⟨l,hl,rfl⟩,rfl⟩
    · rintro ⟨r,hr,hs⟩
      obtain ⟨l,hl,rfl⟩ := normalized_mem.mp hr
      exact ⟨l,hl,List.cons.inj hs |>.1⟩
  rw [source c,source e,same]

private theorem testers_distinct {k v : Nat} :
    Set.InjOn (fun i => normalized (tester k v i)) (↑(Finset.range (2*k)) : Set Nat) := by
  intro i hi j hj same
  have iSmall := Finset.mem_range.mp hi
  have jSmall := Finset.mem_range.mp hj
  have equal := normalized_support same
  rw [tester_support,tester_support] at equal
  have there : offset k v+i+1 ∈ ({v,offset k v+j+1,offset k v+(2*k+j)+1} : Finset Nat) :=
    equal ▸ (by simp)
  have different : offset k v+i+1 ≠ v := by
    unfold offset
    split
    · rename_i split
      rcases split with hz | large <;> omega
    · rename_i split
      have upper : v ≤ 4*k := Nat.le_of_not_gt (fun h => split (Or.inr h))
      omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at there
  rcases there with atVertex | atFirst | atSecond
  · exact (different atVertex).elim
  · omega
  · omega

theorem padded_resists (k bound : Nat) (room : bound < 2*k) (f : CNF Nat) :
    Resists bound (start (query (autarkyPad k f))).2 := by
  apply resists_of_incidence
  intro v hv
  let indices := Finset.range (2*k)
  let mapped := fun i => normalized (tester k v i)
  refine ⟨indices.image mapped,?_,?_⟩
  · rw [Finset.card_image_of_injOn testers_distinct,Finset.card_range]
    exact room
  · intro d hd
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨tester k v i,tester_present hv (Finset.mem_range.mp hi),rfl,_,List.mem_cons_self,rfl⟩

def Fixed (f : CNF Nat) : Prop :=
  AutarkyLogJointFixed f ∧ Resists (max 2 f.length.log2) (start (query f)).2

def fixedSAT : Set (CNF Nat) := {f | Fixed f ∧ f.Satisfiable}

theorem reduction_resists (f : CNF Nat) :
    Resists (2*((SupportBlindReduction.reduceThreeSAT f).length+32)-1)
      (start (query (logAutarkyReduce f))).2 := by
  unfold logAutarkyReduce logAutarkyPad
  have room : 2*((SupportBlindReduction.reduceThreeSAT f).length+32)-1 <
      2*((SupportBlindReduction.reduceThreeSAT f).length+32) := by omega
  exact padded_resists _ _ room _

theorem reduction_fixed (f : CNF Nat) : Fixed (logAutarkyReduce f) := by
  let source := SupportBlindReduction.reduceThreeSAT f
  have guarded := autarky_output_cap source (SupportBlindReduction.reduceThreeSAT_shape f)
  change (logAutarkyReduce f).length.log2 ≤ source.length+32 at guarded
  have budget : max 2 (logAutarkyReduce f).length.log2 <
      2*(source.length+32) := by omega
  exact ⟨logAutarkyReduce_promise f,padded_resists _ _ budget source⟩

theorem reduction_both_signs (f : CNF Nat) {v : Nat} (used : v ∈ (logAutarkyReduce f).vars) (b : Bool) :
    ∃ c ∈ logAutarkyReduce f,(v,b) ∈ c := by
  let source := SupportBlindReduction.reduceThreeSAT f
  exact autarkyPad_both_signs (source.length+32) (by omega) source used b

theorem reduction_orbit_fixed (f : CNF Nat) :
    reduced (query (logAutarkyReduce f)) = ([],(logAutarkyReduce f).map normalized) :=
  reduced_fixed (Nat.le_max_left ..) (reduction_fixed f).2

theorem fixedSAT_npHard : NPHard encCNF fixedSAT := by
  have step : PolyTimeReducible encCNF encCNF ThreeSAT fixedSAT :=
    ⟨logAutarkyReduce,logAutarkyReduce_poly,fun f =>
      ⟨fun yes => ⟨reduction_fixed f,(logAutarkyReduce_correct f).mpr yes⟩,
        fun yes => (logAutarkyReduce_correct f).mp yes.2⟩⟩
  exact ThreeSAT_npHard.trans step

theorem P_eq_NP_of_fixed_solver (solver : AffineCoverLeaf.Query → Bool)
    (time : ComputableInPolyTime solver (encPair XORSAT.encoding (encList XORSAT.encoding)) encBool)
    (correct : ∀ f : CNF Nat, Fixed f → (solver (query f) = true ↔ AffineCoverLeaf.SAT (query f)))
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  let decideSource := solver ∘ query ∘ logAutarkyReduce
  have native : ComputableInPolyTime decideSource encCNF encBool := time.comp (query_poly.comp logAutarkyReduce_poly)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decideSource native _ enc
  intro f
  exact (correct (logAutarkyReduce f) (reduction_fixed f)).trans
    ((query_sat _).trans (logAutarkyReduce_correct f))

#print axioms padded_resists
#print axioms reduction_resists
#print axioms reduction_fixed
#print axioms reduction_both_signs
#print axioms reduction_orbit_fixed
#print axioms fixedSAT_npHard
#print axioms P_eq_NP_of_fixed_solver

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.CNFIncidence
