import ResidualRecursiveSeparatorDepthLower
import ResidualRecursiveSeparatorConnected

namespace CanonicalResidual.FourCube.RecursiveSeparator.DepthExamples

open Cslib.Logic.PL ProjectionWidth
open Guarded (Query)
open Unate (Phases)
open BoundaryStates (MajorityClosed)

def triple (i : Nat) : Clause Nat := [(3*i,true),(3*i+1,true),(3*i+2,true)]

def guards (m : Nat) : CNF Nat := (List.range m).map triple

def binaryFrame (m : Nat) : CNF Nat :=
  (List.range (3*m)).flatMap fun u =>
    ((List.range (3*m)).filter fun v => v != u).map fun v => [(u,true),(v,true)]

def query (m : Nat) : Query := (binaryFrame m,guards m,([],[],[],[]))

theorem row_count (m : Nat) : (guards m).length = m := by simp [guards]

private theorem owner {i : Nat} {l : Literal Nat} (seen : l ∈ triple i) : l.1/3 = i := by
  simp [triple] at seen
  rcases seen with rfl | rfl | rfl <;> omega

private theorem range_triple {i m : Nat} {l : Literal Nat} (small : i < m) (seen : l ∈ triple i) : l.1 < 3*m := by
  simp [triple] at seen
  rcases seen with rfl | rfl | rfl <;> omega

theorem guards_disjoint (m : Nat) : (guards m).Pairwise PackedCover.Apart := by
  unfold guards
  rw [List.pairwise_map]
  apply List.pairwise_lt_range.imp
  intro i j lt l hl r hr eq
  have a := owner hl
  have b := owner hr
  omega

private theorem guard_range {m v : Nat} (seen : v ∈ (guards m).vars) : v < 3*m := by
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp seen
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  exact range_triple (List.mem_range.mp hi) hl

private theorem pair_mem {m u v : Nat} (smallU : u < 3*m) (smallV : v < 3*m) (ne : u ≠ v) :
    [(u,true),(v,true)] ∈ binaryFrame m := by
  apply List.mem_flatMap.mpr
  refine ⟨u,List.mem_range.mpr smallU,List.mem_map.mpr ⟨v,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr smallV,by simp [ne.symm]⟩

private theorem binaryFrame_vars {m v : Nat} (seen : v ∈ (binaryFrame m).vars) : v < 3*m := by
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp seen
  obtain ⟨a,ha,after⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp after
  have hb' := (List.mem_filter.mp hb).1
  simp at hl
  rcases hl with e | e
  · rw [e.1]
    exact List.mem_range.mp ha
  · rw [e.1]
    exact List.mem_range.mp hb'

theorem family_joined (m : Nat) : JoinedGuards (ComponentFrames.frame (query m)) := by
  refine ⟨?_,guards_disjoint m,?_⟩
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp [triple]
  · intro v hv w hw ne
    exact pair_mem (guard_range hv) (guard_range hw) ne

theorem family_width (m : Nat) : Context.Binary (query m).1 ∧ ∀ r ∈ (query m).2.1,r.length ≤ 3 := by
  constructor
  · intro r hr
    obtain ⟨u,_,step⟩ := List.mem_flatMap.mp hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp step
    simp
  · intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    simp [triple]

private theorem root_live {m : Nat} (pos : 0 < m) : 0 ∈ (Examples.bg (query m)).distinctVars := by
  have live : triple 0 ∈ guards m := List.mem_map_of_mem (List.mem_range.mpr pos)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨triple 0,List.mem_append_right _ live,true,by simp [triple]⟩)

private theorem root_connected {m : Nat} (pos : 0 < m) :
    Examples.connectedBy (ComponentFrames.frame (query m)) 0 = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.contains_iff_mem.mpr (root_live pos),List.all_eq_true.mpr ?_⟩
  intro v hv
  by_cases e : v = 0
  · simp [e]
  · have inside := CNF.mem_distinctVars.mp hv
    obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp inside
    have small : v < 3*m := by
      rcases List.mem_append.mp hr with fromBase | fromGuard
      · exact binaryFrame_vars (CNF.mem_vars.mpr ⟨r,fromBase,s,hl⟩)
      · exact guard_range (CNF.mem_vars.mpr ⟨r,fromGuard,s,hl⟩)
    have adjacent := pair_mem (show 0 < 3*m by omega) small (fun e' => e e'.symm)
    exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr (List.mem_append_left _ adjacent)))

private theorem family_no_empty (m : Nat) : ComponentFrames.noEmpty (ComponentFrames.frame (query m)) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · simp only [Bool.not_eq_true',Bool.eq_false_iff]
    intro h
    obtain ⟨u,_,step⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp h)
    obtain ⟨v,_,bad⟩ := List.mem_map.mp step
    contradiction
  · simp only [Bool.not_eq_true',Bool.eq_false_iff]
    intro h
    exact (family_joined m).nonempty [] (List.contains_iff_mem.mp h) rfl

theorem family_refused {k m : Nat} (many : k+12 ≤ m) : synth k (query m) = none := by
  have seen : ComponentFrames.frame (query m) ∈ ComponentFrames.parts (query m) :=
    (Examples.single_part (root_connected (by omega)) (family_no_empty m) _).mpr rfl
  have impossible : complete (assembled k (query m)) ≠ true := by
    intro gate
    obtain ⟨t,compiled⟩ := complete_iff.mp gate _ seen
    have no := discover_none_if_depth_below (family_joined m) k (by simpa [ComponentFrames.frame,query,row_count] using many)
    rw [no] at compiled
    contradiction
  simp [synth,attempt,ready,impossible]

theorem binary_entails_each {m : Nat} {r : Clause Nat} (hr : r ∈ guards m) (a : Nat → Bool)
    (sat : (binaryFrame m).eval a = true) : r.eval a = true := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have lt := List.mem_range.mp hi
  have known := pair_mem (show 3*i < 3*m by omega) (show 3*i+1 < 3*m by omega) (by omega)
  obtain ⟨l,hl,b⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp sat _ known)
  apply (Clause.eval_eq_true_iff ..).mpr
  refine ⟨l,?_,b⟩
  simp at hl
  rcases hl with rfl | rfl <;> simp [triple]

theorem already_binary (m : Nat) (a : Nat → Bool) :
    Guarded.Holds (query m) a ↔ (binaryFrame m).eval a = true := by
  refine ⟨fun h => h.1,fun h => ⟨h,(CNF.eval_eq_true_iff ..).mpr (fun _ hr => binary_entails_each hr a h),?_⟩⟩
  exact ⟨[],List.mem_cons_self,by simp [BoundaryStates.Fits]⟩

theorem family_satisfiable (m : Nat) : ∃ a,Guarded.Holds (query m) a := by
  refine ⟨fun _ => true,(already_binary m _).mpr ((CNF.eval_eq_true_iff ..).mpr ?_)⟩
  intro r hr
  obtain ⟨u,_,withFirst⟩ := List.mem_flatMap.mp hr
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp withFirst
  simp

end CanonicalResidual.FourCube.RecursiveSeparator.DepthExamples
