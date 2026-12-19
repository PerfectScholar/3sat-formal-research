import ResidualGuardedLayerBankBranchComponents
import ResidualGuardedLayerBankBranchCost
import ResidualPhaseHullSplit

namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (mem_local)
open PhaseJoin.Cofactor.HornBlock
open CanonicalResidual.ProjectionWidth.HullSplit (meet)

def answers (k : Nat) (q : Query) : List (Option Bool) :=
  (groups q).map (fun b => Board.run k (part q b))

def run (k : Nat) (q : Query) : Option Bool :=
  if impossible q then some false else meet (answers k q)

def solve (k : Nat) (q : Query) : Option Bool := run k (normalize q)

def checked (k : Nat) (p : CNF Nat × Query) : Option Bool :=
  if p.1 == source p.2 then solve k p.2 else none

private theorem meet_true {as : List (Option Bool)} (hit : meet as = some true) :
    ∀ v ∈ as,v = some true := by
  unfold meet at hit
  split at hit
  · contradiction
  · split at hit
    · rename_i all
      exact fun v used => beq_iff_eq.mp (List.all_eq_true.mp all v used)
    · contradiction

private theorem meet_false {as : List (Option Bool)} (hit : meet as = some false) : some false ∈ as := by
  unfold meet at hit
  split at hit
  · rename_i no
    exact List.contains_iff_mem.mp no
  · split at hit <;> contradiction

private theorem meet_of_definite {as : List (Option Bool)} (ready : ∀ v ∈ as,∃ b,v = some b) :
    ∃ b,meet as = some b := by
  by_cases no : some false ∈ as
  · exact ⟨false,by simp [meet,no]⟩
  · have all : as.all (· == some true) = true := List.all_eq_true.mpr (fun v used => by
      obtain ⟨b,rfl⟩ := ready v used
      cases b
      · exact (no used).elim
      · rfl)
    exact ⟨true,by simp [meet,no,all]⟩

theorem run_exact {k : Nat} {q : Query} {b : Bool} (hit : run k q = some b) :
    b = true ↔ ∃ a,Holds q a := by
  by_cases bad : impossible q = true
  · have eq : false = b := Option.some.inj (by simpa only [run,bad,ite_true] using hit)
    exact ⟨fun h => (Bool.false_ne_true (eq.trans h)).elim,fun ⟨a,w⟩ => (impossible_sound bad a w).elim⟩
  · have live := Bool.eq_false_iff.mpr bad
    have out : meet (answers k q) = some b := by simpa [run,bad] using hit
    cases b with
    | false =>
      obtain ⟨c,_,badAt⟩ := List.mem_map.mp (meet_false out)
      exact ⟨fun h => (Bool.false_ne_true h).elim,fun ⟨a,w⟩ =>
        (Board.run_exact badAt).mpr ⟨a,part_of_model w c⟩⟩
    | true =>
      refine ⟨fun _ => glue live ?_,fun _ => rfl⟩
      intro c uses
      exact (Board.run_exact (meet_true out _ (List.mem_map_of_mem uses))).mp rfl

theorem solve_exact {k : Nat} {q : Query} {b : Bool} (hit : solve k q = some b) :
    b = true ↔ (source q).Satisfiable :=
  (run_exact hit).trans ((exists_congr (normalize_exact q)).trans (source_sat q).symm)

theorem checked_exact {k : Nat} {p : CNF Nat × Query} {b : Bool} (hit : checked k p = some b) :
    b = true ↔ p.1.Satisfiable := by
  unfold checked at hit
  split at hit
  · rename_i layout
    rw [beq_iff_eq.mp layout]
    exact solve_exact hit
  · contradiction

private theorem local_run_total {k : Nat} {q : Query} {xs : Names} (few : xs.length ≤ k)
    (ready : (exclude (board q) xs).Satisfiable) : ∃ b,Board.run k q = some b := by
  obtain ⟨out,pick⟩ := recover_complete (board_width q) few ready
  exact ⟨search k q out.1 out.2,by simp [Board.run,pick]⟩

theorem run_total {k : Nat} {q : Query}
    (ready : ∀ b ∈ groups q,∃ xs : Names,xs.length ≤ k ∧ (exclude (board (part q b)) xs).Satisfiable) :
    ∃ b,run k q = some b := by
  by_cases bad : impossible q = true
  · exact ⟨false,by simp [run,bad]⟩
  · obtain ⟨out,hit⟩ := meet_of_definite (as := answers k q) (fun v used => by
      obtain ⟨b,listed,rfl⟩ := List.mem_map.mp used
      obtain ⟨xs,few,feasible⟩ := ready b listed
      exact local_run_total few feasible)
    exact ⟨out,by simp [run,bad,hit]⟩

theorem solve_total {k : Nat} {q : Query}
    (ready : ∀ b ∈ groups (normalize q),∃ xs : Names,xs.length ≤ k ∧
      ∃ m,Compatible (erase (part (normalize q) b) xs) m) : ∃ b,solve k q = some b := by
  apply run_total
  intro b hit
  obtain ⟨xs,few,feasible⟩ := ready b hit
  exact ⟨xs,few,(possible_iff ..).mpr feasible⟩

theorem board_mono {p q : Query} (extSub : p.1 ⊆ q.1) (plansSub : p.2 ⊆ q.2) : board p ⊆ board q := by
  intro r used
  rcases List.mem_append.mp used with ext | guards
  · apply List.mem_append_left
    obtain ⟨c,atPart,hit⟩ := List.mem_flatMap.mp ext
    exact List.mem_flatMap.mpr ⟨c,extSub atPart,hit⟩
  · apply List.mem_append_right
    obtain ⟨l,atPart,rfl⟩ := List.mem_map.mp guards
    obtain ⟨p,selected,hit⟩ := List.mem_flatMap.mp atPart
    exact List.mem_map.mpr ⟨l,List.mem_flatMap.mpr ⟨p,plansSub selected,hit⟩,rfl⟩

theorem repair_mono {f g : CNF Nat} {xs : Names} (sub : f ⊆ g)
    (ready : (exclude g xs).Satisfiable) : (exclude f xs).Satisfiable := by
  obtain ⟨a,valid⟩ := ready
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hit
  obtain ⟨seen,away⟩ := exclude_mem.mp hit
  exact (CNF.eval_eq_true_iff ..).mp valid r (exclude_mem.mpr ⟨sub seen,away⟩)

theorem board_part_subset (q : Query) (b : Names) : board (part q b) ⊆ board q :=
  board_mono (fun _ h => (mem_local.mp h).1) (fun _ h => (mem_plan.mp h).1)

theorem restrict_repair {q : Query} {xs : Names} (ready : (exclude (board q) xs).Satisfiable) (b : Names) :
    (exclude (board (part q b)) xs).Satisfiable := repair_mono (board_part_subset q b) ready

theorem prior_preserved {k : Nat} {q : Query} {b : Bool} (old : Board.solve k q = some b) :
    solve k q = some b := by
  let p := normalize q
  obtain ⟨xs,few,orientation⟩ := (Board.solve_iff k q).mp ⟨b,old⟩
  have ready := (possible_iff p xs).mpr orientation
  obtain ⟨now,result⟩ := run_total (q := p) (k := k) (fun c _ => ⟨xs,few,restrict_repair ready c⟩)
  have out : solve k q = some now := result
  have agrees := (solve_exact out).trans (Board.solve_exact old).symm
  have eq : now = b := Bool.eq_iff_iff.mpr agrees
  exact eq ▸ out

theorem part_footprint (q : Query) (b : Names) : footprint (part q b) ≤ footprint q := by
  have ext : (encCNF (part q b).1).length ≤ (encCNF q.1).length :=
    length_encList_sublist BatchBinary.encRow List.filter_sublist
  have plans : (encodeBank (part q b).2).length ≤ (encodeBank q.2).length :=
    length_encList_sublist encCNF List.filter_sublist
  change (encPair encCNF encodeBank (part q b)).length ≤ (encPair encCNF encodeBank q).length
  rw [length_encPair,length_encPair]
  exact Nat.add_le_add (by omega) plans

/-- Charge the cofactor searches after the local orientation discovery. -/
def chargePart (weight : Nat → Nat) (k : Nat) (q : Query) : Nat :=
  (recover k (board q)).elim 0 (fun out => charged weight k q out.1 out.2)

def charge (weight : Nat → Nat) (k : Nat) (q : Query) : Nat :=
  if impossible q then 0 else ((groups q).map (fun b => chargePart weight k (part q b))).sum

theorem charge_bound {weight : Nat → Nat} (mono : Monotone weight) (k : Nat) (q : Query) :
    charge weight k q ≤ (scopes q).numVars * (2^(k+1)-1) * weight (footprint q) := by
  let unit := (2^(k+1)-1)*weight (footprint q)
  have each (b : Names) : chargePart weight k (part q b) ≤ unit := by
    unfold chargePart
    cases recover k (board (part q b)) with
    | none => exact Nat.zero_le _
    | some out =>
      exact (charged_bound mono k _ out.1 out.2).trans
        (Nat.mul_le_mul_left _ (mono (part_footprint q b)))
  have total (bs : List Names) : (bs.map (fun b => chargePart weight k (part q b))).sum ≤ bs.length * unit := by
    induction bs with
    | nil => simp
    | cons b tail ih =>
      simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
        using Nat.add_le_add (each b) ih
  unfold charge
  split
  · exact Nat.zero_le _
  · simpa only [unit,Nat.mul_assoc] using (total (groups q)).trans (Nat.mul_le_mul_right unit (group_count q).2)

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components
