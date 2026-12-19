import ResidualOppositeBinarySeparatedShellNative

/-! A mixed probe uses only one exterior pin. The shell part of that probe
has a model for either value at a non-guard shell variable. -/
namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive (pinState_holds)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
  (slice slice_exact)
open ConditionalPartitionParity.Transversal.Range (activeEdge)
open AffineRelativeBasis (holds_append)
open AffineClauseLearning (pin)

set_option maxRecDepth 8500
set_option maxHeartbeats 2300000

def unaryImpossible (q : Query) (v : Nat) (a : Bool) : Bool :=
  !XORSAT.solve (settle (augment (slice q v a))).1

theorem unaryImpossible_sound {q : Query} {v : Nat} {a : Bool}
    (hit : unaryImpossible q v a = true) {m : Assignment}
    (on : AffineUnitPropagation.Holds q m) (value : m v = a) : False := by
  have sliced := (slice_exact q v a m).mpr ⟨on,value⟩
  have packed := (augment_exact _ m).mpr sliced
  have finished := (settle_exact _ m).mpr packed
  have model := (XORSAT.solve_eq_true_iff _).mpr ⟨m,finished.1⟩
  simp [unaryImpossible,model] at hit

theorem unaryImpossible_of_dead_board {q : Query} (dead : XORSAT.solve q.1 = false)
    (v : Nat) (a : Bool) : unaryImpossible q v a = true := by
  unfold unaryImpossible
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨m,good⟩ := (XORSAT.solve_eq_true_iff _).mp hit
  let p := augment (slice q v a)
  have endBoard := RankOneClosure.iterate_board
    (Implication.strengthen (MinimumClause.normalize (RankOneClosure.close p))) _ m good
  have firstBoard : (RankOneClosure.close p).1.Holds m := ((holds_append ..).mp endBoard).2
  have pack := RankOneClosure.iterate_board p _ m firstBoard
  have pinOn : (slice q v a).1.Holds m := ((holds_append ..).mp pack).2
  have board := (pinState_holds q v a m).mp pinOn
  exact Bool.false_ne_true (dead.symm.trans ((XORSAT.solve_eq_true_iff _).mpr ⟨m,board.2⟩))

private theorem restrict_append (f g : CNF Nat) (u : Nat) (a : Bool) :
    CNF.restrict (f ++ g) u a = f.restrict u a ++ g.restrict u a := by
  simp [CNF.restrict,List.filter_append,List.map_append]

private theorem away_var {p : Zone} {f : CNF Nat} (scope : bodyOn p f) {v : Nat}
    (off : p v = false) : v ∉ f.vars := by
  intro h
  obtain ⟨r,inF,b,l⟩ := CNF.mem_vars.mp h
  exact Bool.false_ne_true (off.symm.trans (scope r inF (v,b) l))

theorem localRows_no_uniform {b : Bool} {s : Bool} {e : Edge} :
    row s e ∉ localRows b := by
  intro seen
  let p := activeEdge b
  change row s e ∈ [[(p.1,false),(p.2,true)],[(p.2,false),(p.1,true)]] at seen
  simp only [row,List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,Prod.mk.injEq] at seen
  rcases seen with first | second <;> cases s <;> simp_all

private theorem slicedShell_no_uniform (b : Bool) (u : Nat) (a : Bool) (s : Bool) (e : Edge) :
    row s e ∉ (slice (localShell b) u a).2 := by
  intro used
  obtain ⟨r,src,_,eq⟩ := CNF.mem_restrict.mp used
  have width : r.length = 2 := by
    cases b <;> simp only [localShell,localRows,activeEdge,ite_true,ite_false,Bool.false_eq_true,
      List.mem_cons,List.not_mem_nil,or_false] at src <;> rcases src with rfl | rfl <;> rfl
  have sub : (row s e).Sublist r := eq ▸ List.filter_sublist
  have same : row s e = r := sub.eq_of_length (by simp [row,width])
  exact localRows_no_uniform (same.symm ▸ src)

private theorem bank_empty {f : CNF Nat}
    (all : ∀ s e, row s e ∉ f) : collect f = ([],[]) := by
  apply Prod.ext
  · exact List.eq_nil_iff_forall_not_mem.mpr fun e h => all true e (collect_exact.1.mp h)
  · exact List.eq_nil_iff_forall_not_mem.mpr fun e h => all false e (collect_exact.2.mp h)

private theorem collect_append (f g : CNF Nat) : collect (f ++ g) =
    ((collect f).1 ++ (collect g).1,(collect f).2 ++ (collect g).2) := by
  simp [collect,List.flatMap_append]

theorem augment_separates_unreadable {l q j : Query} (board : boardEq j.1 (joined l q).1)
    (rows : j.2 = (joined l q).2) (unreadable : ∀ s e, row s e ∉ l.2) :
    boardEq (augment j).1 (joined l (augment q)).1 ∧ rowsEq (augment j).2 (joined l (augment q)).2 := by
  have same : collect j.2 = collect q.2 := by
    rw [rows,joined,collect_append,bank_empty unreadable]
    rfl
  refine ⟨?_,?_⟩
  · intro a
    simp only [augment,replace,same,holds_append,board a,joined]
    tauto
  · intro r
    have keeps : r ∈ l.2 → r ∉ clauses (close (collect q.2)) := by
      intro src h
      rcases List.mem_append.mp h with pos | neg
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp pos
        exact unreadable true e src
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp neg
        exact unreadable false e src
    change r ∈ keepUncovered (j.2,clauses (close (collect j.2))) ↔
      r ∈ l.2 ++ keepUncovered (q.2,clauses (close (collect q.2)))
    rw [same,rows]
    simp only [joined,keepUncovered,List.mem_filter,List.mem_append,Bool.not_eq_true']
    constructor
    · rintro ⟨(left | right),off⟩
      · exact .inl left
      · exact .inr ⟨right,off⟩
    · rintro (left | ⟨right,off⟩)
      · exact ⟨.inl left,by simpa using keeps left⟩
      · exact ⟨.inr right,off⟩

private theorem mixed_slices {q : Query} (scope : located (other low) q) (b : Bool)
    {u v : Nat} (hu : u < 5) (hv : 5 ≤ v) (a c : Bool) :
    let s := slice (slice (joined (localShell b) q) u a) v c
    let l := slice (localShell b) u a
    let r := slice q v c
    boardEq s.1 (joined l r).1 ∧ s.2 = (joined l r).2 := by
  have outsideU : u ∉ q.2.vars := away_var scope.2 (by simp [other,low,hu])
  have insideV : v ∉ ((slice (localShell b) u a).2).vars := away_var
    (slice_located (localShell_located b) (by simp [low,hu]) a).2 (by simp [low,show ¬ v < 5 by omega])
  refine ⟨fun m => ?_,?_⟩
  · change AffineSystem.Holds (pin (v,c) :: pin (u,a) :: ((localShell b).1 ++ q.1)) m ↔
      AffineSystem.Holds ((pin (u,a) :: (localShell b).1) ++ (pin (v,c) :: q.1)) m
    simp only [List.cons_append,AffineClauseVolume.cons_holds,holds_append]
    tauto
  · change ((CNF.restrict (localRows b ++ q.2) u a).restrict v c) = _
    rw [restrict_append,CNF.restrict_eq_self_of_notMem_vars outsideU,restrict_append]
    have lowBody : (localRows b).restrict u a = (slice (localShell b) u a).2 := rfl
    rw [lowBody,CNF.restrict_eq_self_of_notMem_vars insideV]
    rfl

def constantOffGuard (b a : Bool) (v : Nat) : Bool := if v = 0 then b else a

theorem constantOffGuard_model (b a : Bool) :
    AffineUnitPropagation.Holds (localShell b) (constantOffGuard b a) := by
  constructor
  · intro e used
    obtain rfl := List.mem_singleton.mp used
    rw [AffineClauseVolume.pin_holds]
    simp [constantOffGuard]
  · change (localRows b).eval (constantOffGuard b a) = true
    cases b <;> cases a <;> decide +kernel

theorem shell_slice_live (b : Bool) {u : Nat} (away : u ≠ 0) (a : Bool) :
    XORSAT.solve (settle (slice (localShell b) u a)).1 = true := by
  let m := constantOffGuard b a
  have fixed : m u = a := by simp [m,constantOffGuard,away]
  have good := (slice_exact (localShell b) u a m).mpr ⟨constantOffGuard_model b a,fixed⟩
  exact (XORSAT.solve_eq_true_iff _).mpr ⟨m,((settle_exact _ m).mpr good).1⟩

theorem mixed_phase_exact {q : Query} (scope : located (other low) q) (b : Bool)
    {u v : Nat} (hu : u < 5) (away : u ≠ 0) (hv : 5 ≤ v) (a c : Bool) :
    phaseImpossible (joined (localShell b) q) (u,v) a c = unaryImpossible q v c := by
  let s := slice (slice (joined (localShell b) q) u a) v c
  let l := slice (localShell b) u a
  let r := slice q v c
  have parts : boardEq s.1 (joined l r).1 ∧ s.2 = (joined l r).2 := mixed_slices scope b hu hv a c
  have folded := augment_separates_unreadable parts.1 parts.2 (slicedShell_no_uniform b u a)
  have pointL : located low l := slice_located (localShell_located b) (by simp [low,hu]) a
  have pointR : located (other low) (augment r) :=
    augment_located (slice_located scope (by simpa [other,low] using hv) c)
  have eq := settle_solve_product pointL pointR folded.1 folded.2
  change (!XORSAT.solve (settle (augment s)).1) = !XORSAT.solve (settle (augment r)).1
  rw [eq,shell_slice_live b away a,Bool.true_and]

end CanonicalResidual.OppositeBinaryBalance.Separated
