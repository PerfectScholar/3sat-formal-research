import ResidualSameScopeClosedHornNative
import ResidualGuardedLayerBankBranchConflictNative

namespace CanonicalResidual.ConditionalHornPairs

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor.HornBlock
open BinaryHeadBundles (Head order clause eval_order)
open GuardedLayerCut.Bank.Horn.Branch (eraseRow)

set_option maxRecDepth 19500
set_option maxHeartbeats 2300000

abbrev Lit := Literal Nat
abbrev Row := Clause Nat
abbrev Rows := CNF Nat
abbrev Occurrence := Head × Option Lit

def emit (r : Row) : List Occurrence :=
  match r with
  | [x,y] => [((x,y),none)]
  | [x,y,z] => [((x,y),some z),((x,z),some y),((y,z),some x)]
  | _ => []

def raw (f : Rows) : List Occurrence := f.flatMap emit

def away (h : Head) (v : Nat) : Bool := h.1.1 != v && h.2.1 != v

def survives (p : Occurrence) (v : Nat) (b : Bool) : Bool :=
  away p.1 v && (p.2 != some (v,b))

theorem away_exact (h : Head) (v : Nat) : away h v = true ↔ ∀ l ∈ clause h,l.1 ≠ v := by
  simp [away,clause]

theorem emit_checks (r : Row) (small : r.length ≤ 3) :
    (emit r).map (fun p => clause p.1) = Orientation.rowChecks r := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals first | rfl | (simp at small; omega)

private theorem emit_coverage {r : Row} {p : Occurrence} (found : p ∈ emit r) (l : Lit) :
    l ∈ r ↔ l ∈ clause p.1 ∨ p.2 = some l := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  all_goals try exact (List.not_mem_nil found).elim
  · obtain rfl := List.mem_singleton.mp found
    simp [clause]
  · simp only [emit,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl | rfl | rfl <;> simp [clause] <;> tauto

theorem restrict_erase {r : Row} {v : Nat} {b : Bool} (notOn : (v,b) ∉ r) :
    r.filter (· ≠ (v,!b)) = eraseRow [v] r := by
  unfold eraseRow
  apply List.filter_congr
  rintro ⟨n,s⟩ seen
  by_cases equal : n = v
  · subst n
    have opposite : s ≠ b := fun h => notOn (h ▸ seen)
    cases s <;> cases b <;> simp_all
  · simp [equal]

theorem survivors {r : Row} {p : Occurrence} (found : p ∈ emit r) {v : Nat} {b : Bool} :
    survives p v b = true ↔ (v,b) ∉ r ∧ ∀ l ∈ clause p.1,l.1 ≠ v := by
  rw [survives,Bool.and_eq_true,away_exact]
  constructor
  · rintro ⟨unassigned,notTail⟩
    refine ⟨fun hit => ?_,unassigned⟩
    rcases (emit_coverage found (v,b)).mp hit with endpoint | tail
    · exact unassigned (v,b) endpoint rfl
    · simp [tail] at notTail
  · rintro ⟨untouched,unassigned⟩
    exact ⟨unassigned,by
      have noTail : p.2 ≠ some (v,b) := fun h =>
        untouched ((emit_coverage found (v,b)).mpr (.inr h))
      simpa using noTail⟩

def liveRows (f : Rows) (v : Nat) (b : Bool) : Rows :=
  ((raw f).filter fun p => survives p v b).map (fun p => clause p.1)

theorem live_mem {f : Rows} (small : ∀ r ∈ f,r.length ≤ 3) (v : Nat) (b : Bool) (c : Row) :
    c ∈ liveRows f v b ↔ c ∈ Orientation.checks (f.restrict v b) := by
  constructor
  · intro found
    obtain ⟨p,passing,rfl⟩ := List.mem_map.mp found
    obtain ⟨selected,on⟩ := List.mem_filter.mp passing
    obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp selected
    obtain ⟨untouched,other⟩ := (survivors used).mp on
    let q := r.filter (· ≠ (v,!b))
    have qmem : q ∈ f.restrict v b := CNF.mem_restrict.mpr ⟨r,hr,untouched,rfl⟩
    have original : clause p.1 ∈ Orientation.rowChecks r := by
      rw [← emit_checks r (small r hr)]
      exact List.mem_map_of_mem used
    apply List.mem_flatMap.mpr
    refine ⟨q,qmem,?_⟩
    change clause p.1 ∈ Orientation.rowChecks (r.filter (· ≠ (v,!b)))
    rw [restrict_erase untouched,GuardedLayerCut.Bank.Horn.Branch.Board.row_checks_erase]
    exact GuardedLayerCut.Bank.Horn.Branch.Board.exclude_mem.mpr ⟨original,by simpa using other⟩
  · intro found
    obtain ⟨q,hq,selected⟩ := List.mem_flatMap.mp found
    obtain ⟨r,hr,untouched,rfl⟩ := CNF.mem_restrict.mp hq
    rw [restrict_erase untouched,GuardedLayerCut.Bank.Horn.Branch.Board.row_checks_erase] at selected
    obtain ⟨original,other⟩ := GuardedLayerCut.Bank.Horn.Branch.Board.exclude_mem.mp selected
    rw [← emit_checks r (small r hr)] at original
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp original
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨r,hr,used⟩,
      (survivors used).mpr ⟨untouched,by simpa using other⟩⟩)

def normalize (p : Occurrence) : Occurrence := (order p.1.1 p.1.2,p.2)

def recorded (f : Rows) : List Occurrence := (raw f).map normalize

theorem normalize_survives (p : Occurrence) (v : Nat) (b : Bool) :
    survives (normalize p) v b = survives p v b := by
  obtain ⟨⟨x,y⟩,tail⟩ := p
  unfold normalize
  simp only [survives,away]
  unfold order
  split
  · rfl
  · simp only [Bool.and_comm]

theorem normalize_eval (p : Occurrence) (a : Nat → Bool) :
    (clause (normalize p).1).eval a = (clause p.1).eval a :=
  eval_order _ _ _

#print axioms restrict_erase
#print axioms survivors
#print axioms emit_checks
#print axioms live_mem
#print axioms normalize_survives

end CanonicalResidual.ConditionalHornPairs
