import ResidualAffineCoverGroupedSolve

namespace CanonicalResidual.PhaseJoin.AffineCoverGrouped.PathCover

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query Denials)
open AffineCoverGuard.Restriction (rank)

set_option maxRecDepth 12500
set_option maxHeartbeats 2900000

def gate : Eqn := ⟨[0],false⟩
def leftEnd : Equations := [gate,⟨[1],false⟩]
def rightEnd (n : Nat) : Equations := [gate,⟨[n+1],true⟩]
def edge (i : Nat) : Equations := [gate,⟨[i+1,i+2],true⟩]

def path (n : Nat) : Denials :=
  leftEnd :: rightEnd n :: (List.range n).map edge

def problem (n : Nat) : Query := ([],path n)

private theorem gate_exact (a : Assignment) : gate.Holds a ↔ a 0 = false := by
  simp [gate,AffineEquation.Holds,Bool.zero_eq_false]

private theorem left_exact (a : Assignment) :
    leftEnd.Holds a ↔ gate.Holds a ∧ a 1 = false := by
  simp [leftEnd,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

private theorem right_exact (n : Nat) (a : Assignment) :
    (rightEnd n).Holds a ↔ gate.Holds a ∧ a (n+1) = true := by
  simp [rightEnd,AffineSystem.Holds,AffineEquation.Holds,Bool.zero_eq_false]

private theorem edge_exact (i : Nat) (a : Assignment) :
    (edge i).Holds a ↔ gate.Holds a ∧ a (i+1) ≠ a (i+2) := by
  have bit : ∀ b c : Bool,(b + c = true) ↔ b ≠ c := by decide
  simp only [edge,AffineSystem.Holds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true]
  change gate.Holds a ∧ (a (i+1) + (a (i+2) + 0) = true) ↔ _
  rw [add_zero,bit]

private theorem path_mem {n : Nat} {d : Equations} :
    d ∈ path n ↔ d = leftEnd ∨ d = rightEnd n ∨ ∃ i < n,edge i = d := by
  simp only [path,List.mem_cons,List.mem_map,List.mem_range]

theorem full_cover (n : Nat) (a : Assignment) (on : gate.Holds a) :
    ∃ d ∈ path n,d.Holds a := by
  by_contra none
  have first : a 1 = true := by
    cases eq : a 1
    · exact (none ⟨leftEnd,path_mem.mpr (Or.inl rfl),(left_exact a).mpr ⟨on,eq⟩⟩).elim
    · rfl
  have links (i : Nat) (used : i < n) : a (i+1) = a (i+2) := by
    by_contra apart
    exact none ⟨edge i,path_mem.mpr (Or.inr (Or.inr ⟨i,used,rfl⟩)),(edge_exact i a).mpr ⟨on,apart⟩⟩
  have along (i : Nat) (within : i ≤ n) : a (i+1) = true := by
    induction i with
    | zero => exact first
    | succ i ih =>
      change a (i+2) = true
      rw [← links i (by omega)]
      exact ih (by omega)
  exact none ⟨rightEnd n,path_mem.mpr (Or.inr (Or.inl rfl)),(right_exact n a).mpr ⟨on,along n le_rfl⟩⟩

private def upper : Assignment := fun v => decide (0 < v)
private def cut (i : Nat) : Assignment := fun v => decide (0 < v ∧ v ≤ i+1)

private theorem cut_edge (i j : Nat) : (edge j).Holds (cut i) ↔ j = i := by
  rw [edge_exact,gate_exact]
  have atFirst : cut i (j+1) = decide (j ≤ i) := by
    have positive : 0 < j+1 := by omega
    have bound : j+1 ≤ i+1 ↔ j ≤ i := by omega
    simp only [cut,positive,true_and,bound]
  have atSecond : cut i (j+2) = decide (j < i) := by
    have positive : 0 < j+2 := by omega
    have bound : j+2 ≤ i+1 ↔ j < i := by omega
    simp only [cut,positive,true_and,bound]
  rw [atFirst,atSecond]
  by_cases low : j < i
  · have apart : j ≠ i := by omega
    simp [cut,low,low.le,apart]
  · by_cases eq : j = i
    · subst j
      simp [cut]
    · have beyond : ¬ j ≤ i := by omega
      simp [cut,low,beyond,eq]

theorem each_denial_necessary (n : Nat) {d : Equations} (used : d ∈ path n) :
    ∃ a : Assignment,gate.Holds a ∧ d.Holds a ∧
      ∀ other ∈ path n,other.Holds a → other = d := by
  rcases path_mem.mp used with rfl | rfl | ⟨i,inRange,rfl⟩
  · let a : Assignment := fun _ => false
    refine ⟨a,(gate_exact _).mpr rfl,(left_exact _).mpr ⟨(gate_exact _).mpr rfl,rfl⟩,?_⟩
    intro d used on
    rcases path_mem.mp used with rfl | rfl | ⟨i,_,rfl⟩
    · rfl
    · have hit := ((right_exact n a).mp on).2
      simp [a] at hit
    · exact (((edge_exact i a).mp on).2 rfl).elim
  · have gateOn : gate.Holds upper := (gate_exact _).mpr rfl
    refine ⟨upper,gateOn,(right_exact _ _).mpr ⟨gateOn,by simp [upper]⟩,?_⟩
    intro d used on
    rcases path_mem.mp used with rfl | rfl | ⟨i,_,rfl⟩
    · have hit := ((left_exact upper).mp on).2
      simp [upper] at hit
    · rfl
    · have apart := ((edge_exact i upper).mp on).2
      simp [upper] at apart
  · let a := cut i
    refine ⟨a,(gate_exact _).mpr rfl,(cut_edge i i).mpr rfl,?_⟩
    intro d used on
    rcases path_mem.mp used with rfl | rfl | ⟨j,_,rfl⟩
    · have hit := ((left_exact a).mp on).2
      simp [a,cut] at hit
    · have hit := ((right_exact n a).mp on).2
      have beyond : ¬ n+1 ≤ i+1 := by omega
      simp [a,cut,beyond] at hit
    · rw [(cut_edge i j).mp on]

private theorem edge_injective : Function.Injective edge := by
  intro i j same
  have name := congrArg (fun d : Equations => ((d.getD 1 gate).vars.getD 0 0)) same
  change i+1 = j+1 at name
  omega

private theorem path_nodup (n : Nat) : (path n).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,List.nodup_cons.mpr ⟨?_,List.Nodup.map edge_injective List.nodup_range⟩⟩
  · simp [leftEnd,rightEnd,edge]
  · simp [rightEnd,edge]

theorem minimum_cover_size (n : Nat) (rows : Denials) (sub : rows ⊆ path n)
    (covered : ∀ a : Assignment,gate.Holds a → ∃ d ∈ rows,d.Holds a) : n+2 ≤ rows.length := by
  have needed : path n ⊆ rows := by
    intro d used
    obtain ⟨a,on,_,only⟩ := each_denial_necessary n used
    obtain ⟨x,hx,xOn⟩ := covered a on
    exact (only x (sub hx) xOn) ▸ hx
  have finsetSub : (path n).toFinset ⊆ rows.toFinset := fun d h =>
    List.mem_toFinset.mpr (needed (List.mem_toFinset.mp h))
  have counts := (Finset.card_le_card finsetSub).trans (List.toFinset_card_le rows)
  rw [List.toFinset_card_of_nodup (path_nodup n)] at counts
  simpa [path,Nat.add_assoc] using counts

private theorem pair_rank {e : Eqn} (free : ∃ a : Assignment,gate.Holds a ∧ ¬ e.Holds a) :
    rank [] [gate,e] = 2 := by
  have first : AffineWidthTwo.implies (([] : Equations),gate) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro imp
    have yes := (AffineWidthTwo.implies_exact ..).mp imp (fun _ => true) (by simp [AffineSystem.Holds])
    exact (by decide : true ≠ false) ((gate_exact _).mp yes)
  have second : AffineWidthTwo.implies ([gate],e) = false := by
    obtain ⟨a,on,off⟩ := free
    exact Bool.eq_false_of_not_eq_true fun imp => off ((AffineWidthTwo.implies_exact ..).mp imp a
      (by simpa [AffineSystem.Holds] using on))
  simp [rank,AffineRelativeBasis.select,AffineRelativeBasis.step,first,second]

theorem path_rank_two {n : Nat} {d : Equations} (used : d ∈ path n) : rank [] d = 2 := by
  rcases path_mem.mp used with rfl | rfl | ⟨i,_,rfl⟩
  · apply pair_rank
    exact ⟨upper,(gate_exact _).mpr rfl,by simp [upper,AffineEquation.Holds,Bool.zero_eq_false]⟩
  · apply pair_rank
    exact ⟨fun _ => false,(gate_exact _).mpr rfl,by simp [AffineEquation.Holds,Bool.zero_eq_false]⟩
  · apply pair_rank
    exact ⟨fun _ => false,(gate_exact _).mpr rfl,by simp [AffineEquation.Holds,Bool.zero_eq_false]⟩

theorem finds_path_cover (n : Nat) :
    ∃ r ∈ equations (problem n),∀ a : Assignment,r.Holds a ↔ ¬ gate.Holds a := by
  have proper : ProperSide [] gate := by
    refine ⟨⟨fun _ => false,(side_exact ..).mpr ⟨(gate_exact _).mpr rfl,by simp [AffineSystem.Holds]⟩⟩,?_⟩
    intro all
    have yes := all (fun _ => true) (by simp [AffineSystem.Holds])
    exact (by decide : true ≠ false) ((gate_exact _).mp yes)
  have covers : RawCover (problem n) gate := by
    intro a _ on
    obtain ⟨d,used,hit⟩ := full_cover n a on
    have inside (t : Assignment) (_ : AffineSystem.Holds [] t) (fit : d.Holds t) : gate.Holds t := by
      rcases path_mem.mp used with rfl | rfl | ⟨i,_,rfl⟩
      · exact ((left_exact t).mp fit).1
      · exact ((right_exact n t).mp fit).1
      · exact ((edge_exact i t).mp fit).1
    exact ⟨d,used,⟨a,by simpa [problem] using hit⟩,path_rank_two used,inside,hit⟩
  obtain ⟨r,used,same⟩ := equations_complete proper covers
  exact ⟨r,used,fun a => same a (by simp [problem,AffineSystem.Holds])⟩

end CanonicalResidual.PhaseJoin.AffineCoverGrouped.PathCover

