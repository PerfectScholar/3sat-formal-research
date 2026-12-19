import ResidualGuardedParityDelayedAffineView
import ResidualGuardedParityDelayedFactoredExample
import ResidualGuardedParityDelayedFactoredCoupledCut

/-! The coupled lower-bound cut is small in its independent coordinates. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView

open Cofactor (Assignment)
open AffineRows (Eqn)
open Coupling (width copyName pairName labelBound Target)
open AffineLower (first second good)
open OrderLower (leftName rightName)

def coupledView (n : Nat) (v : Nat) : Eqn :=
  if v < width n then ⟨[v],false⟩
  else if v < 2*width n then ⟨[v-width n],false⟩
  else if v < labelBound n then
    let offset := v-2*width n
    ⟨[offset/width n,offset%width n],false⟩
  else ⟨[v],false⟩

theorem coupledView_arity (n v : Nat) : (coupledView n v).vars.length ≤ 2 := by
  unfold coupledView
  split
  · exact Nat.le_succ 1
  · split
    · exact Nat.le_succ 1
    · split
      · exact le_rfl
      · exact Nat.le_succ 1

private theorem value_one (v : Nat) (a : Assignment) :
    value ⟨[v],false⟩ a = a v := by
  simp [value,← Bool.zero_eq_false]

private theorem value_two (u v : Nat) (a : Assignment) :
    value ⟨[u,v],false⟩ a = a u + a v := by
  simp [value,← Bool.zero_eq_false]

theorem decoded_origin {n v : Nat} (below : v < width n) (a : Assignment) :
    decode (coupledView n) a v = a v := by
  simp only [decode,coupledView,ite_eq_left below,value_one]

theorem decoded_copy {n : Nat} (i : Fin (width n)) (a : Assignment) :
    decode (coupledView n) a (copyName i) = a i := by
  have inside := i.isLt
  have above : ¬ copyName i < width n := by unfold copyName; omega
  have below : copyName i < 2*width n := by unfold copyName; omega
  have offset : copyName i - width n = i := by unfold copyName; omega
  simp only [decode,coupledView,ite_eq_right above,ite_eq_left below,offset,value_one]

theorem decoded_pair {n : Nat} (i j : Fin (width n)) (a : Assignment) :
    decode (coupledView n) a (pairName i j) = a i + a j := by
  have above : ¬ pairName i j < width n := by unfold pairName; omega
  have beyond : ¬ pairName i j < 2*width n := by unfold pairName; omega
  have offset : pairName i j - 2*width n = width n*i+j := by unfold pairName; omega
  have div : (width n*i+j)/width n = i := by
    rw [Nat.mul_add_div i.pos,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have mod : (width n*i+j)%width n = j := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  simp only [decode,coupledView,ite_eq_right above,ite_eq_right beyond,ite_eq_left (Coupling.pair_lt_bound i j),
    offset,div,mod,value_two]

theorem decode_fixed {n : Nat} {a : Assignment} (target : Target n a) :
    decode (coupledView n) a = a := by
  funext v
  by_cases firstBand : v < width n
  · exact decoded_origin firstBand a
  · by_cases secondBand : v < 2*width n
    · let i : Fin (width n) := ⟨v-width n,by omega⟩
      have label : copyName i = v := by
        change width n+(v-width n) = v
        omega
      rw [← label,decoded_copy,target.2.1 i]
    · by_cases thirdBand : v < labelBound n
      · let offset := v-2*width n
        have pos : 0 < width n := by
          by_contra no
          have zero : width n = 0 := by omega
          simp [labelBound,zero] at thirdBand
        have length : offset < width n * width n := by
          unfold labelBound at thirdBand
          rw [pow_two] at thirdBand
          dsimp only [offset]
          omega
        let i : Fin (width n) := ⟨offset/width n,(Nat.div_lt_iff_lt_mul pos).mpr length⟩
        let j : Fin (width n) := ⟨offset%width n,Nat.mod_lt _ pos⟩
        have label : pairName i j = v := by
          change 2*width n+(width n*(offset/width n)+offset%width n) = v
          rw [Nat.div_add_mod]
          dsimp only [offset]
          omega
        rw [← label,decoded_pair,target.2.2 i j]
      · simp only [decode,coupledView,ite_eq_right firstBand,ite_eq_right secondBand,ite_eq_right thirdBand,value_one]

private theorem singleton_value (v : Nat) (b : Bool) (a : Assignment) :
    Local (singleton v b) a ↔ a v = b := by
  have h := pinBody_exact v b [] a
  change Holds [singleton v b] a ↔ a v = b ∧ Holds [] a at h
  rw [holds_cons] at h
  simpa [Holds] using h

theorem pairFactor_exact (l r : Nat) (a : Assignment) :
    Local (orFactor l r) a ↔ (a l || a r) = true := by
  rw [orFactor,suffixUnion_exact]
  simp only [holds_cons,singleton_value]
  have empty : Holds [] a := by simp [Holds]
  cases a l <;> cases a r <;> simp [empty]

def sources (n : Nat) : Body := pairFactors (List.finRange n)

theorem sources_exact (n : Nat) (a : Assignment) :
    Holds (sources n) a ↔ ∀ i : Fin n, (a (leftName i) || a (rightName i)) = true := by
  simp only [sources,pairFactors,Holds,List.forall_mem_map,List.mem_finRange,forall_true_left,pairFactor_exact]

theorem sources_valid (n : Nat) : Valid (sources n) := by
  have checked := (Factored.reached_agrees 2 ((stages [] (first n++second n)).take (first n).length)).1
  rw [actual_factored_cut n 2 (by decide)] at checked
  exact checked _ List.mem_cons_self

def initial : List Entry := [(good,[])]

theorem decode_exact (n : Nat) (a : Assignment) :
    (∃ x, Holds (sources n) x ∧ decode (coupledView n) x = a) ↔ Target n a := by
  constructor
  · rintro ⟨x,source,rfl⟩
    refine ⟨?_,?_,?_⟩
    · intro i
      obtain ⟨left,right⟩ := Coupling.origin_pair_bounds i
      rw [decoded_origin left,decoded_origin right]
      exact (sources_exact n x).mp source i
    · intro i
      rw [decoded_copy,decoded_origin i.isLt]
    · intro i j
      rw [decoded_pair,decoded_origin i.isLt,decoded_origin j.isLt]
  · intro target
    exact ⟨a,(sources_exact n a).mpr target.1,decode_fixed target⟩

theorem encoded_cut (n : Nat) (a : Assignment) :
    visible (coupledView n) (sources n) initial good (pending (Coupling.pre n) (Coupling.post n)) a
      ↔ Target n a := by
  rw [← Coupling.accepted_at_cut n a]
  constructor
  · rintro ⟨x,⟨body,_⟩,visibleBits⟩
    exact ⟨decode (coupledView n) x,(Coupling.history_exact n _).mpr
      ((decode_exact n _).mp ⟨x,body,rfl⟩),visibleBits⟩
  · rintro ⟨b,hit,visibleBits⟩
    obtain ⟨x,body,rfl⟩ := (decode_exact n b).mpr ((Coupling.history_exact n b).mp hit)
    exact ⟨x,⟨body,(good,[]),List.mem_cons_self,rfl,by simp [Cslib.Logic.PL.AffineSystem.Holds]⟩,visibleBits⟩

theorem encoded_cut_size (n : Nat) :
    (sources n).length = n ∧ ∀ f ∈ sources n, f.2.length = 2 := by
  refine ⟨by simp [sources,pairFactors],?_⟩
  intro f hf
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
  exact orFactor_length (leftName i) (rightName i)

theorem suffix_exact (n : Nat) (ss : List Event) :
    solve (coupledView n) (sources n) ss initial = true ↔
      ∃ a, Target n a ∧ accepts (history ss a good) = true := by
  rw [solve_exact _ _ (sources_valid n)]
  constructor
  · rintro ⟨x,s,⟨body,z,hz,state,_⟩,accepted⟩
    obtain rfl := List.mem_singleton.mp hz
    change good = s at state
    exact ⟨decode (coupledView n) x,(decode_exact n _).mp ⟨x,body,rfl⟩,state.symm ▸ accepted⟩
  · rintro ⟨a,abide,accept⟩
    obtain ⟨x,body,rfl⟩ := (decode_exact n a).mpr abide
    exact ⟨x,good,⟨body,(good,[]),List.mem_cons_self,rfl,by simp [Cslib.Logic.PL.AffineSystem.Holds]⟩,accept⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView.encoded_cut
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView.encoded_cut_size
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView.coupledView_arity
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView.suffix_exact
