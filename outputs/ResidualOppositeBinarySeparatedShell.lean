import ResidualOppositeBinarySeparatedProduct

namespace CanonicalResidual.OppositeBinaryBalance.Separated

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineDenialFusion (Query)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
  (slice)
open ConditionalPartitionParity.Transversal (deficientRaw)
open ConditionalPartitionParity.Transversal.Range (raw shell exterior phaseInput activeEdge)
open AffineRelativeBasis (holds_append)
open AffineClauseLearning (pin)

set_option maxRecDepth 8500
set_option maxHeartbeats 1900000

def low : Zone := fun v => decide (v < 5)

def localRows (b : Bool) : CNF Nat :=
  let e := activeEdge b
  [[(e.1,false),(e.2,true)],[(e.2,false),(e.1,true)]]

def localShell (b : Bool) : Query := ([pin (0,b)],localRows b)

def exteriorOnly (f : CNF Nat) : Query := ([],f.relabel exterior)

private theorem restrict_append (f g : CNF Nat) (u : Nat) (a : Bool) :
    (CNF.restrict (f ++ g) u a) = f.restrict u a ++ g.restrict u a := by
  simp [CNF.restrict,List.filter_append,List.map_append]

theorem shell_phase_product (f : CNF Nat) (b : Bool) :
    phaseInput f b = joined (localShell b) (exteriorOnly f) := by
  have off : 0 ∉ (f.relabel exterior).vars := by
    rw [CNF.vars_relabel]
    intro h
    obtain ⟨v,_,hv⟩ := List.mem_map.mp h
    change v + 5 = 0 at hv
    omega
  have fixed : deficientRaw.2.restrict 0 b = localRows b := by cases b <;> rfl
  apply Prod.ext
  · rfl
  · change (CNF.restrict (deficientRaw.2 ++ f.relabel exterior) 0 b) = _
    rw [restrict_append,fixed,CNF.restrict_eq_self_of_notMem_vars off]
    rfl

theorem localShell_located (b : Bool) : located low (localShell b) := by
  constructor
  · intro e used v member
    obtain rfl := List.mem_singleton.mp used
    obtain rfl := List.mem_singleton.mp member
    change low 0 = true
    decide
  · intro r used l found
    cases b <;> simp only [localShell,localRows,activeEdge,ite_true,Bool.false_eq_true,ite_false,
      List.mem_cons,List.not_mem_nil,or_false] at used <;>
      rcases used with rfl | rfl <;>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at found <;>
      rcases found with rfl | rfl <;> decide

theorem exterior_located (f : CNF Nat) : located (other low) (exteriorOnly f) := by
  refine ⟨fun _ h => (List.not_mem_nil h).elim,?_⟩
  intro r used l found
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp found
  change (!decide (x.1+5 < 5)) = true
  simp

private theorem on_not_var {p : Zone} {f : CNF Nat} (scope : bodyOn p f) {v : Nat}
    (away : p v = false) : v ∉ f.vars := by
  intro h
  obtain ⟨r,used,b,lit⟩ := CNF.mem_vars.mp h
  have inside := scope r used (v,b) lit
  exact Bool.false_ne_true (away.symm.trans inside)

theorem slice_located {p : Zone} {q : Query} (scope : located p q) {u : Nat}
    (inside : p u = true) (a : Bool) : located p (slice q u a) := by
  constructor
  · intro e used v present
    rcases List.mem_cons.mp used with rfl | prior
    · obtain rfl := List.mem_singleton.mp present
      exact inside
    · exact scope.1 e prior v present
  · intro r used l still
    obtain ⟨s,prior,_,same⟩ := CNF.mem_restrict.mp used
    rw [← same] at still
    exact scope.2 s prior l ((List.mem_filter.mp still).1)

theorem augment_located {p : Zone} {q : Query} (scope : located p q) :
    located p (augment q) := by
  constructor
  · intro e used v yes
    rcases List.mem_append.mp used with learned | old
    · obtain ⟨edge,inBank,rfl⟩ := List.mem_map.mp learned
      have one : ∃ b : Bool, row b edge ∈ q.2 := by
        rcases List.mem_append.mp inBank with pos | neg
        · exact ⟨true,retained_source _ (List.mem_append_left _ (List.mem_map_of_mem pos))⟩
        · exact ⟨false,retained_source _ (List.mem_append_right _ (List.mem_map_of_mem neg))⟩
      obtain ⟨b,m⟩ := one
      simp only [equation,List.mem_cons,List.not_mem_nil,or_false] at yes
      rcases yes with rfl | rfl
      · exact scope.2 _ m _ List.mem_cons_self
      · exact scope.2 _ m _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact scope.1 e old v yes
  · intro r used
    exact scope.2 r (List.mem_filter.mp used).1

theorem pair_located {p : Zone} {q : Query} (scope : located p q)
    {u v : Nat} (hu : p u = true) (hv : p v = true) (a c : Bool) :
    located p (pairSlice q (u,v) a c) :=
  augment_located (slice_located (slice_located scope hu a) hv c)

theorem outside_pair_located (f : CNF Nat) {u v : Nat} (hu : 5 ≤ u) (hv : 5 ≤ v) (a c : Bool) :
    located (other low) (pairSlice (exteriorOnly f) (u,v) a c) :=
  pair_located (exterior_located f) (by simpa [other,low] using hu) (by simpa [other,low] using hv) a c

private theorem shell_collect_empty (b : Bool) : collect (localRows b) = ([],[]) := by
  cases b <;> decide +kernel

private theorem collect_append (f g : CNF Nat) : collect (f ++ g) =
    ((collect f).1 ++ (collect g).1,(collect f).2 ++ (collect g).2) := by
  simp [collect,List.flatMap_append]

private theorem shell_not_covered (b : Bool) (bank : Bank) {r : Clause Nat}
    (src : r ∈ localRows b) : r ∉ clauses bank := by
  intro h
  obtain ⟨s,e,eq⟩ : ∃ s : Bool, ∃ e : Edge, row s e = r := by
    rcases List.mem_append.mp h with pos | neg
    · obtain ⟨e,_,eq⟩ := List.mem_map.mp pos
      exact ⟨true,e,eq⟩
    · obtain ⟨e,_,eq⟩ := List.mem_map.mp neg
      exact ⟨false,e,eq⟩
  have one : e ∈ (localRows b).flatMap (read s) :=
    List.mem_flatMap.mpr ⟨r,src,read_exact.mpr eq⟩
  cases s
  · have two : e ∈ (collect (localRows b)).2 := one
    rw [shell_collect_empty] at two
    exact List.not_mem_nil two
  · have two : e ∈ (collect (localRows b)).1 := one
    rw [shell_collect_empty] at two
    exact List.not_mem_nil two

private theorem peelBoard (b : Bool) (s : Query) :
    boardEq (augment (s.1 ++ (localShell b).1,localRows b ++ s.2)).1
      (joined (localShell b) (augment s)).1 := by
  have collectSame : collect (localRows b ++ s.2) = collect s.2 := by
    rw [collect_append,shell_collect_empty]
    rfl
  intro a
  simp only [augment,replace,joined,collectSame,holds_append]
  tauto

private theorem peelRows (b : Bool) (s : Query) :
    rowsEq (augment (s.1 ++ (localShell b).1,localRows b ++ s.2)).2
      (joined (localShell b) (augment s)).2 := by
  have collectSame : collect (localRows b ++ s.2) = collect s.2 := by
    rw [collect_append,shell_collect_empty]
    rfl
  intro r
  simp only [augment,replace,joined,collectSame,keepUncovered,List.mem_filter,List.mem_append,
    Bool.not_eq_true']
  constructor
  · rintro ⟨(left | right),off⟩
    · exact .inl left
    · exact .inr ⟨right,off⟩
  · rintro (left | ⟨right,off⟩)
    · exact ⟨.inl left,by simpa using shell_not_covered b _ left⟩
    · exact ⟨.inr right,off⟩

private theorem slices_product (q : Query) (b : Bool) {u v : Nat} (hu : 5 ≤ u) (hv : 5 ≤ v)
    (a c : Bool) :
    let j := slice (slice (joined (localShell b) q) u a) v c
    let p := slice (slice q u a) v c
    boardEq j.1 (p.1 ++ (localShell b).1) ∧ j.2 = localRows b ++ p.2 := by
  have uOff : u ∉ (localRows b).vars := on_not_var (localShell_located b).2 (by simp [low,show ¬ u < 5 by omega])
  have vOff : v ∉ (localRows b).vars := on_not_var (localShell_located b).2 (by simp [low,show ¬ v < 5 by omega])
  refine ⟨fun m => ?_,?_⟩
  · change AffineSystem.Holds (pin (v,c) :: pin (u,a) :: ((localShell b).1 ++ q.1)) m ↔
      AffineSystem.Holds ((pin (v,c) :: pin (u,a) :: q.1) ++ (localShell b).1) m
    simp only [List.cons_append,AffineClauseVolume.cons_holds,holds_append]
    tauto
  · change ((CNF.restrict (localRows b ++ q.2) u a).restrict v c) = _
    rw [restrict_append,CNF.restrict_eq_self_of_notMem_vars uOff,restrict_append,
      CNF.restrict_eq_self_of_notMem_vars vOff]
    rfl

private theorem localShell_satisfiable (b : Bool) : XORSAT.solve (settle (localShell b)).1 = true := by
  let a (i : Nat) := (i == 0) && b
  have good : AffineUnitPropagation.Holds (localShell b) a := by
    refine ⟨?_,?_⟩
    · intro e placed
      obtain rfl := List.mem_singleton.mp placed
      rw [AffineClauseVolume.pin_holds]
      simp [a]
    · cases b <;> decide +kernel
  exact (XORSAT.solve_eq_true_iff _).mpr ⟨_,((settle_exact ..).mpr good).1⟩

theorem exterior_query_probe_exact {q : Query} (scope : located (other low) q)
    (b : Bool) {u v : Nat} (hu : 5 ≤ u) (hv : 5 ≤ v) (a c : Bool) :
    phaseImpossible (joined (localShell b) q) (u,v) a c = phaseImpossible q (u,v) a c := by
  let s := slice (slice q u a) v c
  let j := slice (slice (joined (localShell b) q) u a) v c
  let split := (s.1 ++ (localShell b).1,localRows b ++ s.2)
  have pieces : boardEq j.1 split.1 ∧ j.2 = split.2 := slices_product q b hu hv a c
  have boards : boardEq (augment j).1 (augment split).1 := by
    intro m
    change (parity (close (collect j.2)) ++ j.1).Holds m ↔
      (parity (close (collect split.2)) ++ split.1).Holds m
    rw [pieces.2,holds_append,holds_append,pieces.1 m]
  have bodies (r : Clause Nat) : r ∈ (augment j).2 ↔ r ∈ (augment split).2 := by
    change r ∈ keepUncovered (j.2,clauses (close (collect j.2))) ↔
      r ∈ keepUncovered (split.2,clauses (close (collect split.2)))
    rw [pieces.2]
  have extLoc : located (other low) (augment s) :=
    pair_located scope (by simpa [other,low] using hu) (by simpa [other,low] using hv) a c
  have result := settle_solve_product (localShell_located b) extLoc
    (fun m => (boards m).trans (peelBoard b s m)) (fun z => (bodies z).trans (peelRows b s z))
  change (!XORSAT.solve (settle (augment j)).1) = !XORSAT.solve (settle (augment s)).1
  rw [result,localShell_satisfiable,Bool.true_and]

theorem exterior_probe_exact (f : CNF Nat) (b : Bool) {u v : Nat} (hu : 5 ≤ u) (hv : 5 ≤ v)
    (a c : Bool) :
    phaseImpossible (phaseInput f b) (u,v) a c = phaseImpossible (exteriorOnly f) (u,v) a c := by
  rw [shell_phase_product]
  exact exterior_query_probe_exact (exterior_located f) b hu hv a c

theorem exterior_probes_share (f : CNF Nat) {u v : Nat} (hu : 5 ≤ u) (hv : 5 ≤ v) (a c : Bool) :
    phaseImpossible (phaseInput f false) (u,v) a c = phaseImpossible (phaseInput f true) (u,v) a c :=
  (exterior_probe_exact f false hu hv a c).trans (exterior_probe_exact f true hu hv a c).symm

end CanonicalResidual.OppositeBinaryBalance.Separated
