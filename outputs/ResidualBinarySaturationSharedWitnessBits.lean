
import ResidualBinarySaturationSharedMatching

namespace CanonicalResidual.LocalBinary.SharedAssembly

open Cslib.Logic.PL
open TwoTerminal (Names)

set_option maxHeartbeats 1250000

def words : Nat → List (List Bool)
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

theorem words_complete {k : Nat} {bits : List Bool} (length : bits.length = k) : bits ∈ words k := by
  induction k generalizing bits with
  | zero => simp_all [words]
  | succ k ih =>
    cases bits with
    | nil => simp at length
    | cons b bits =>
      have tail : bits.length = k := Nat.succ.inj length
      cases b
      · exact List.mem_append_left _ (List.mem_map_of_mem (ih tail))
      · exact List.mem_append_right _ (List.mem_map_of_mem (ih tail))

def readBits (ns : Names) (bits : List Bool) : Names :=
  (ns.zip bits).filterMap (fun p => if p.2 then some p.1 else none)

def modelEval (f : CNF Nat) (pos : Names) : Bool := f.eval pos.contains

/-- Only the k-bit local table is searched, and its result is a list of true names. -/
def localTruth (k : Nat) (f : CNF Nat) (ns : Names) : Names :=
  (((words k).find? (fun w => modelEval f (readBits ns w))).map (readBits ns)).getD []

theorem readBits_subset (ns : Names) (bits : List Bool) : readBits ns bits ⊆ ns := by
  intro v hv
  obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp hv
  have id : p.1 = v := by
    split at eq
    · exact Option.some.inj eq
    · contradiction
  have used : p.1 ∈ ns := by
    obtain ⟨a,b⟩ := p
    exact (List.of_mem_zip hp).1
  exact id ▸ used

theorem localTruth_subset (k : Nat) (f : CNF Nat) (ns : Names) : localTruth k f ns ⊆ ns := by
  unfold localTruth
  cases (words k).find? (fun w => modelEval f (readBits ns w)) with
  | none => exact fun _ h => (List.not_mem_nil h).elim
  | some w => exact readBits_subset ns w

private theorem zip_pattern (ns : Names) (a : Nat → Bool) (rest : List Bool) :
    ns.zip (ns.map a ++ rest) = ns.map (fun v => (v,a v)) := by
  induction ns with
  | nil => rfl
  | cons t ns ih => simp [ih]

theorem localTruth_complete {k : Nat} {f : CNF Nat} {ns : Names}
    (fit : ns.length ≤ k) (active : f.vars ⊆ ns) (sat : f.Satisfiable) :
    modelEval f (localTruth k f ns) = true := by
  obtain ⟨a,good⟩ := sat
  let w := ns.map a ++ List.replicate (k-ns.length) false
  have len : w.length = k := by simp [w,Nat.add_sub_of_le fit]
  have yes : modelEval f (readBits ns w) = true := by
    rw [modelEval]
    apply (CNF.eval_congr (fun v hv => ?_)).trans good
    have readable : v ∈ readBits ns w ↔ a v = true := by
      simp [readBits,w,zip_pattern,List.filterMap_map,active hv]
    exact Bool.eq_iff_iff.mpr (List.contains_iff_mem.trans readable)
  unfold localTruth
  cases found : (words k).find? (fun w => modelEval f (readBits ns w)) with
  | none => exact ((List.find?_eq_none.mp found) w (words_complete len) yes).elim
  | some out =>
    change modelEval f (readBits ns out) = true
    exact List.find?_some (p := fun w : List Bool => modelEval f (readBits ns w)) found

#print axioms localTruth_subset
#print axioms localTruth_complete

end CanonicalResidual.LocalBinary.SharedAssembly
