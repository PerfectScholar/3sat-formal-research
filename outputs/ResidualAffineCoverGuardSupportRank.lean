import ResidualAffineCoverGuardRestrictionLinear

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineRelativeBasis (holds_append select_length select_exact select_minimal compact_append)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.GuardBasis (compact)
open Linear (Pins patch patch_relative pin_row)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (relative)

set_option maxRecDepth 11200
set_option maxHeartbeats 1800000

theorem absolute_append (base other : Equations) :
    rank [] (base ++ other) = rank [] base + rank base other := by
  have absCompact (es : Equations) : (compact es).length = rank [] es := by
    simpa only [List.nil_append,show compact [] = [] from rfl,List.append_nil]
      using congrArg List.length (compact_append [] es)
  rw [← absCompact,compact_append,List.length_append,absCompact]
  exact Nat.add_comm (rank base other) (rank [] base)

theorem rank_entailment {a b : Equations} (live : XORSAT.Satisfiable a)
    (entails : Entails a b) :
    rank [] b ≤ rank [] a ∧ (rank [] a ≤ rank [] b → Entails b a) := by
  obtain ⟨x,on⟩ := live
  have ab : XORSAT.Satisfiable (b ++ a) := ⟨x,(holds_append ..).mpr ⟨entails x on,on⟩⟩
  have ba : XORSAT.Satisfiable (a ++ b) := ⟨x,(holds_append ..).mpr ⟨on,entails x on⟩⟩
  have join := chain (base := []) (h := a) (d := b) (by simpa using ab)
  rw [List.append_nil,List.append_nil,(rank_zero_iff ab).mpr entails,Nat.add_zero] at join
  refine ⟨by omega,fun bound => (rank_zero_iff ba).mp ?_⟩
  omega

theorem rank_equivalent {a b : Equations} (live : XORSAT.Satisfiable a)
    (same : ∀ x : Assignment,a.Holds x ↔ b.Holds x) : rank [] a = rank [] b := by
  obtain ⟨x,on⟩ := live
  refine Nat.le_antisymm ?_ (rank_entailment ⟨x,on⟩ (fun y => (same y).mp)).1
  exact (rank_entailment ⟨x,(same x).mp on⟩ (fun y => (same y).mpr)).1

def pinList (xs : List Nat) (a : Assignment) : Equations :=
  xs.map fun v => ⟨[0,v],relative a v⟩

theorem pinList_exact (xs : List Nat) (a b : Assignment) :
    (pinList xs a).Holds b ↔ Pins xs.toFinset (relative a) b := by
  simp only [pinList,AffineSystem.Holds,List.forall_mem_map,List.mem_toFinset,pin_row,Pins]

theorem pinList_rank (xs : List Nat) (a : Assignment) (unique : xs.Nodup) (nz : 0 ∉ xs) :
    rank [] (pinList xs a) = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs v ih =>
    obtain ⟨before,unused⟩ := List.nodup_append.mp unique |>.imp id (And.right)
    have nz₀ : 0 ∉ xs := fun h => nz (List.mem_append_left _ h)
    have vn : 0 ∉ ({v} : Finset Nat) := by
      intro on
      have eq := Finset.mem_singleton.mp on
      exact nz (List.mem_append_right xs (List.mem_singleton.mpr eq))
    let e : Eqn := ⟨[0,v],relative a v⟩
    have live : XORSAT.Satisfiable (([e] : Equations) ++ pinList xs a) := by
      refine ⟨a,(holds_append ..).mpr ⟨?_,(pinList_exact ..).mpr (fun _ _ => rfl)⟩⟩
      simp [AffineSystem.Holds,e,pin_row]
    have onlyOne : rank (pinList xs a) [e] ≤ 1 := select_length _ _
    have notZero : rank (pinList xs a) [e] ≠ 0 := by
      intro zero
      let b := patch {v} (fun _ => !(relative a v)) a
      have keep : (pinList xs a).Holds b := (pinList_exact ..).mpr (by
        intro x hx
        have ne : x ≠ v := fun same => unused x (List.mem_toFinset.mp hx) x (by simp [same]) rfl
        simp [b,patch_relative vn,ne])
      have bad := (rank_zero_iff live).mp zero b keep
      have hit := (pin_row ..).mp (bad e (by simp))
      have neq : ∀ t : Bool, (!t) ≠ t := by decide
      apply neq (relative a v)
      simpa only [e,b,patch_relative vn,Finset.mem_singleton_self,ite_true] using hit
    have added : rank (pinList xs a) [e] = 1 := by omega
    have eq : pinList (xs ++ [v]) a = pinList xs a ++ [e] := by simp [pinList,e]
    rw [eq,absolute_append,ih before nz₀,added,List.length_append,List.length_singleton]

theorem pinRows_rank (s : Finset Nat) (a : Assignment) (nz : 0 ∉ s) :
    rank [] (pinRows s a) = s.card := by
  change rank [] (pinList s.toList a) = s.card
  simpa only [Finset.length_toList] using
    pinList_rank s.toList a s.nodup_toList (fun h => nz (Finset.mem_toList.mp h))

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction
