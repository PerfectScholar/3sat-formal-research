import ResidualCyclicWindowDegreeTwoSaturation
import ResidualCyclicWindowDegreeTwoBatchNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)
open ScheduleAnchors (headFirst headFirst_exact headFirst_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 6500000

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev F := encCNF
private abbrev O := encOption B

private abbrev growth (f : Formula) : Nat := 32 * (F f).length + 42

private theorem step_bits {original f : Formula} (active : f.distinctVars ⊆ original.distinctVars) :
    (F (project f)).length ≤ (F f).length + growth original * (selected f).length := by
  let fresh := (keys f (selected f)).flatMap (summarize f (selected f))
  have rowBound (r : Clause Nat) (hr : r ∈ fresh) :
      (R r).length ≤ 2 * (4 * (F original).length + 5) := by
    obtain ⟨key,hkey,inside⟩ := List.mem_flatMap.mp hr
    have full : r ∈ project f := List.mem_append_right _ hr
    have litBound (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 2 * (F original).length + 2 := by
      obtain ⟨v,s⟩ := l
      have out : v ∈ (project f).distinctVars :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,full,s,hl⟩)
      have live := CNF.mem_distinctVars.mp (active (project_names out).1)
      obtain ⟨c,hc,t,ht⟩ := CNF.mem_vars.mp live
      have size : (N v).length ≤ (F original).length := calc
        _ ≤ (L (v,t)).length := length_le_encPair_left N B _
        _ ≤ (R c).length := SizedListEncoding.length_elem_le c _ ht
        _ ≤ (F original).length := SizedListEncoding.length_elem_le (encL := encList R) original c hc
      change (encPair N B (v,s)).length ≤ _
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    have bound := length_encList_le L r litBound
    rw [show 2 * (2 * (F original).length + 2) + 1 = 4 * (F original).length + 5 by omega] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (summarize_width inside))
  have old : (F (TwoTerminal.outsideRows f (selected f))).length ≤ (F f).length :=
    length_encList_sublist R List.filter_sublist
  have count : fresh.length ≤ 2 * (selected f).length :=
    (summaries_count ..).trans (Nat.mul_le_mul_left _ (keys_count ..))
  have extra : (F fresh).length ≤ growth original * (selected f).length := calc
    _ ≤ fresh.length * (2 * (2 * (4 * (F original).length + 5)) + 1) := length_encList_le R fresh rowBound
    _ ≤ (2 * (selected f).length) * (2 * (2 * (4 * (F original).length + 5)) + 1) :=
      Nat.mul_le_mul_right _ count
    _ = (2 * (2 * (2 * (4 * (F original).length + 5)) + 1)) * (selected f).length := by ac_rfl
    _ = _ := by
      rw [show 2 * (2 * (2 * (4 * (F original).length + 5)) + 1) = growth original by simp [growth]; omega]
  simpa only [project,output,encCNF,encList_append,List.length_append] using Nat.add_le_add old extra

private def sizeInvariant (original current : Formula) : Prop :=
  current.distinctVars ⊆ original.distinctVars ∧
    (F current).length ≤ (F original).length +
      growth original * (original.distinctVars.length - current.distinctVars.length)

private theorem sizes_grow {original current : Formula} (known : sizeInvariant original current) :
    sizeInvariant original (project current) := by
  have remaining : (project current).distinctVars ⊆ current.distinctVars :=
    fun _ h => (project_names h).1
  have within := (CNF.nodup_distinctVars current).length_le_of_subset known.1
  have charge := selected_and_surviving current
  have used : original.distinctVars.length - current.distinctVars.length + (selected current).length ≤
      original.distinctVars.length - (project current).distinctVars.length := by omega
  refine ⟨fun _ h => known.1 (remaining h),?_⟩
  calc
    _ ≤ (F current).length + growth original * (selected current).length := step_bits known.1
    _ ≤ ((F original).length + growth original * (original.distinctVars.length - current.distinctVars.length)) +
        growth original * (selected current).length := Nat.add_le_add_right known.2 _
    _ = (F original).length + growth original *
        (original.distinctVars.length - current.distinctVars.length + (selected current).length) := by
      rw [Nat.mul_add,Nat.add_assoc]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ used) _

private theorem saturation_machine :
    ComputableInPolyTime settle F F ∧ ∀ f,sizeInvariant f (settle f) := by
  let count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have grows : PolyBounded (fun f : Formula => (F f).length) growth :=
    ((PolyBounded.const 32).mul .self).add (.const 42)
  exact iterate_spec count id' project_poly (fun f _ g => sizeInvariant f g)
    (fun f => ⟨fun _ h => h,by simp⟩)
    (fun _ _ _ _ h => sizes_grow h)
    (PolyBounded.self.add (grows.mul count.polyBounded))
    (fun _ _ _ _ h => h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _))

theorem settle_poly : ComputableInPolyTime settle F F := saturation_machine.1

theorem settle_bits (f : Formula) :
    (F (settle f)).length ≤ (F f).length + growth f * f.distinctVars.length :=
  (saturation_machine.2 f).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _)

theorem finishBinary_admits (f : Formula) :
    (∃ b,TwoTerminal.finishBinary f = some b) ↔ ∀ r ∈ f,r.length ≤ 2 := by
  change (∃ b,(if f.all (fun r => decide (r.length ≤ 2)) then some (TwoSAT.solve f) else none) = some b) ↔ _
  split <;> simp_all [List.all_eq_true]

private theorem settle_after_binary {f : Formula} (narrow : ∀ r ∈ project f,r.length ≤ 2) :
    ∀ r ∈ settle f,r.length ≤ 2 := by
  unfold settle
  cases how : f.distinctVars.length with
  | zero =>
    have empty : eligible f = [] := by
      by_contra live
      have fewer := project_decreases live
      omega
    simpa only [Function.iterate_zero,Function.id_def,project_fixed.mpr empty] using narrow
  | succ n =>
    rw [Function.iterate_succ_apply]
    exact binary_stays narrow


def settledBinary (f : Formula) : Option Bool := TwoTerminal.finishBinary (settle f)

theorem settledBinary_exact {f : Formula} {b : Bool} (out : settledBinary f = some b) :
    b = true ↔ f.Satisfiable :=
  (TwoTerminal.finishBinary_sound out).trans (settle_sat f)

theorem settledBinary_poly : ComputableInPolyTime settledBinary F O :=
  TwoTerminal.finishBinary_poly.comp settle_poly

theorem settledBinary_admits (f : Formula) :
    (∃ b,settledBinary f = some b) ↔
      ∀ r ∈ f,2 < r.length → ∃ l ∈ r,l.1 ∉ (settle f).distinctVars :=
  (finishBinary_admits (settle f)).trans (settles_binary_iff f)

def settledFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (settledBinary (wireQuotient q)).orElse (fun _ => headFirst d q)
  else none

theorem settledFirst_exact {d : Nat} {q : CopyQuery} {b : Bool} (out : settledFirst d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold settledFirst at out
  split at out
  · rename_i distinct
    apply orElse_sound _ (fun _ => headFirst_exact) out
    intro c got
    exact (settledBinary_exact got).trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct))
  · contradiction

theorem settledFirst_poly (d : Nat) : ComputableInPolyTime (settledFirst d) encCopyQuery O :=
  wireDistinct_poly.ite
    (orElse_poly (settledBinary_poly.comp wireQuotient_poly) (headFirst_poly d)) (const none)

theorem settledFirst_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : degreeTwoFirst d q = some b) :
    settledFirst d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases fast : settledBinary (wireQuotient q) with
    | some c =>
      have found : settledFirst d q = some c := by simp [settledFirst,distinct,fast]
      have same : c = b := Bool.eq_iff_iff.mpr ((settledFirst_exact found).trans (degreeTwoFirst_exact old).symm)
      exact same ▸ found
    | none =>
      cases first : TwoTerminal.finishBinary (project (wireQuotient q)) with
      | none => simpa [degreeTwoFirst,settledFirst,distinct,first,fast] using old
      | some c =>
        have binary := (finishBinary_admits _).mp ⟨c,first⟩
        obtain ⟨out,hout⟩ := (finishBinary_admits _).mpr (settle_after_binary binary)
        change settledBinary (wireQuotient q) = some out at hout
        simp [fast] at hout
  · simp [degreeTwoFirst,distinct] at old

#print axioms step_bits
#print axioms settle_bits
#print axioms settle_poly
#print axioms settledBinary_exact
#print axioms settledBinary_poly
#print axioms settledBinary_admits
#print axioms settledFirst_exact
#print axioms settledFirst_poly
#print axioms settledFirst_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch
