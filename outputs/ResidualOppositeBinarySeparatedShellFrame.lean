import ResidualOppositeBinarySeparatedRoute

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Equations)
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
  (slice slice_exact)
open ConditionalPartitionParity.Transversal.Range (activeEdge)
open AffineRelativeBasis (holds_append)
open Feedback (Target parityRow parityRow_exact)

set_option maxRecDepth 8500
set_option maxHeartbeats 2500000

def ShellFrame (b : Bool) (L : Equations) : Prop :=
  boardOn low L ∧ ∀ a, L.Holds (constantOffGuard b a)

theorem base_shell_frame (b : Bool) : ShellFrame b (localShell b).1 :=
  ⟨(localShell_located b).1,fun a => (constantOffGuard_model b a).1⟩

theorem active_edge_geometry (b : Bool) :
    (activeEdge b).1 < 5 ∧ (activeEdge b).2 < 5 ∧
      (activeEdge b).1 ≠ 0 ∧ (activeEdge b).2 ≠ 0 ∧ (activeEdge b).1 < (activeEdge b).2 := by
  cases b <;> decide +kernel

theorem shellFrame_add_equality {b : Bool} {L : Equations} (ok : ShellFrame b L) :
    ShellFrame b (parityRow (activeEdge b,false) :: L) := by
  obtain ⟨u,v,uz,vz,_⟩ := active_edge_geometry b
  constructor
  · intro e member n used
    rcases List.mem_cons.mp member with rfl | before
    · simp only [parityRow,List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl
      · simp [low,u]
      · simp [low,v]
    · exact ok.1 e before n used
  · intro bit
    rw [AffineSystem.Holds,List.forall_mem_cons,parityRow_exact]
    refine ⟨?_,ok.2 bit⟩
    change (constantOffGuard b bit (activeEdge b).1 ^^ constantOffGuard b bit (activeEdge b).2) = false
    simp [constantOffGuard,uz,vz]

private theorem shell_model {b : Bool} {L : Equations} (ok : ShellFrame b L) (a : Bool) :
    AffineUnitPropagation.Holds (L,localRows b) (constantOffGuard b a) :=
  ⟨ok.2 a,(constantOffGuard_model b a).2⟩

theorem shell_board_live {b : Bool} {L : Equations} (ok : ShellFrame b L) :
    XORSAT.solve (settle (L,localRows b)).1 = true :=
  (XORSAT.solve_eq_true_iff _).mpr ⟨_,((settle_exact ..).mpr (shell_model ok false)).1⟩

theorem shell_single_live {b : Bool} {L : Equations} (ok : ShellFrame b L)
    {u : Nat} (nz : u ≠ 0) (a : Bool) :
    XORSAT.solve (settle (slice (L,localRows b) u a)).1 = true := by
  have val : constantOffGuard b a u = a := by simp [constantOffGuard,nz]
  have fit := (slice_exact (L,localRows b) u a _).mpr ⟨shell_model ok a,val⟩
  exact (XORSAT.solve_eq_true_iff _).mpr ⟨_,((settle_exact ..).mpr fit).1⟩

theorem settle_empty_row {q : Query} (bad : [] ∈ q.2) :
    XORSAT.solve (settle q).1 = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  obtain ⟨m,model⟩ := (XORSAT.solve_eq_true_iff _).mp live
  have part := RankOneClosure.iterate_board
    (Implication.strengthen (MinimumClause.normalize (RankOneClosure.close q))) _ m model
  have first : (RankOneClosure.close q).1.Holds m := ((holds_append ..).mp part).2
  have simple : RankOneClosure.Local (RankOneClosure.close q).1 [] := by
    refine ⟨⟨[],true⟩,fun _ _ => ?_⟩
    simp [AffineEquation.Holds,Bool.zero_eq_false]
  have impossible := (RankOneClosure.close_stable q).2 [] bad simple m first
  simp at impossible

theorem shell_pair_solve {b : Bool} {L : Equations} (ok : ShellFrame b L) (a c : Bool) :
    XORSAT.solve (settle (slice (slice (L,localRows b) (activeEdge b).1 a) (activeEdge b).2 c)).1 =
      (a == c) := by
  by_cases same : a = c
  · subst c
    obtain ⟨_,_,u,v,_⟩ := active_edge_geometry b
    have atU : constantOffGuard b a (activeEdge b).1 = a := by simp [constantOffGuard,u]
    have atV : constantOffGuard b a (activeEdge b).2 = a := by simp [constantOffGuard,v]
    have once := (slice_exact (L,localRows b) (activeEdge b).1 a _).mpr ⟨shell_model ok a,atU⟩
    have both := (slice_exact (slice (L,localRows b) (activeEdge b).1 a) (activeEdge b).2 a _).mpr ⟨once,atV⟩
    rw [beq_self_eq_true]
    exact (XORSAT.solve_eq_true_iff _).mpr ⟨_,((settle_exact ..).mpr both).1⟩
  · have empty : [] ∈ (slice (slice (L,localRows b) (activeEdge b).1 a) (activeEdge b).2 c).2 := by
      change [] ∈ ((localRows b).restrict (activeEdge b).1 a).restrict (activeEdge b).2 c
      cases b <;> cases a <;> cases c <;> first | contradiction | decide +kernel
    exact (settle_empty_row empty).trans (Bool.eq_false_iff.mpr (fun h => same (beq_iff_eq.mp h))).symm

def exteriorOpen (q : Query) : Bool :=
  XORSAT.solve (settle (augment q)).1 && !mixedScan q

theorem exteriorOpen_refutes {q : Query} (closed : exteriorOpen q = false) :
    ¬ ∃ a : Assignment, AffineUnitPropagation.Holds q a := by
  rintro ⟨a,model⟩
  have live := (XORSAT.solve_eq_true_iff _).mpr ⟨a,((settle_exact ..).mpr ((augment_exact ..).mpr model)).1⟩
  have mixed : mixedScan q = false := Bool.eq_false_iff.mpr (fun h => mixedScan_refutes h ⟨a,model⟩)
  simp [exteriorOpen,live,mixed] at closed

theorem exteriorOpen_board_live {q : Query} (openQ : exteriorOpen q = true) :
    XORSAT.solve q.1 = true := by
  have live := (Bool.and_eq_true_iff.mp openQ).1
  obtain ⟨m,model⟩ := (XORSAT.solve_eq_true_iff _).mp live
  have part := RankOneClosure.iterate_board
    (Implication.strengthen (MinimumClause.normalize (RankOneClosure.close (augment q)))) _ m model
  have first : (RankOneClosure.close (augment q)).1.Holds m := ((holds_append ..).mp part).2
  have packed := RankOneClosure.iterate_board (augment q) _ m first
  exact (XORSAT.solve_eq_true_iff _).mpr ⟨m,((holds_append ..).mp packed).2⟩

end CanonicalResidual.OppositeBinaryBalance.Separated
