import ResidualAffineSignalExteriorOneSignal

/-! Two Boolean squares sharing zero give a seven-profile exterior.
Deleting their common zero cannot be represented with one extra signal. -/
namespace CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal.Obstruction

open Cslib Cslib.Logic.PL PhaseJoin
open TwoTerminal (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (Phases rowYes row_yes_exact accepts)
open AffineHull (bit)
open MixedSummary.Small (Stamped)

set_option maxRecDepth 14500
set_option maxHeartbeats 9500000

def pairTest (ns : Names) (chosen : Phases) (p : Pins) : Bool :=
  ns.all fun v => ns.all fun w => chosen.any fun t => (bit t v == bit p v) && (bit t w == bit p w)

theorem binary_from_pairs {ns : Names} {chosen : Phases} {p : Pins} {g : CNF Nat}
    (nonempty : ns ≠ []) (form : Stamped ns p) (stamped : ∀ t ∈ chosen,Stamped ns t)
    (scope : ∀ r ∈ g,r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ ns)
    (valid : ∀ t ∈ chosen,accepts g t = true) (supported : pairTest ns chosen p = true) : accepts g p = true := by
  have pair {v w : Nat} (hv : v ∈ ns) (hw : w ∈ ns) :=
    List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp supported v hv) w hw)
  apply List.all_eq_true.mpr
  intro r used
  obtain ⟨width,names⟩ := scope r used
  have reads {t : Pins} (st : Stamped ns t) : rowYes t r = r.eval (bit t) :=
    (congrArg (rowYes · r) st).trans (row_yes_exact names (bit t))
  suffices ∃ t ∈ chosen,∀ l ∈ r,bit t l.1 = bit p l.1 by
    obtain ⟨t,ht,same⟩ := this
    have row := List.all_eq_true.mp (valid t ht) r used
    rw [reads (stamped t ht),Clause.eval_congr same] at row
    exact (reads form).trans row
  cases r with
  | nil =>
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨t,ht,_⟩ := pair hv hv
    exact ⟨t,ht,fun _ used => (List.not_mem_nil used).elim⟩
  | cons a tail =>
    have ha := names a List.mem_cons_self
    cases tail with
    | nil =>
      obtain ⟨t,ht,both⟩ := pair ha ha
      exact ⟨t,ht,fun l hl => (List.mem_singleton.mp hl).symm ▸ beq_iff_eq.mp (Bool.and_eq_true_iff.mp both).1⟩
    | cons b rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at width; omega)
      subst rest
      obtain ⟨t,ht,both⟩ := pair ha (names b (by simp))
      obtain ⟨first,second⟩ := Bool.and_eq_true_iff.mp both
      refine ⟨t,ht,fun l hl => ?_⟩
      rcases List.mem_cons.mp hl with rfl | last
      · exact beq_iff_eq.mp first
      · obtain rfl := List.mem_singleton.mp last
        exact beq_iff_eq.mp second

theorem affine_from_triple {ns : Names} {g : Equations} {p x y z : Pins}
    (scope : ∀ e ∈ g,e.vars ⊆ ns) (ax : g.Holds (bit x)) (ay : g.Holds (bit y)) (az : g.Holds (bit z))
    (mix : ∀ v ∈ ns,bit p v = bit x v + (bit y v + bit z v)) : g.Holds (bit p) := by
  intro e used
  have a := ax e used
  have b := ay e used
  have c := az e used
  unfold AffineEquation.Holds at a b c ⊢
  rw [List.map_congr_left (fun v hv => mix v (scope e used hv)),List.sum_map_add,List.sum_map_add,a,b,c]
  cases e.rhs <;> decide

def names : Names := [0,1,2,3]
def signal : Nat := 4
def point (x y z w : Bool) : Pins := [(0,x),(1,y),(2,z),(3,w)]
def zero : Pins := point false false false false

private def x : Pins := point true false false false
private def y : Pins := point false true false false
private def z : Pins := point false false true false
private def w : Pins := point false false false true
private def xw : Pins := point true false false true
private def yz : Pins := point false true true false

def positive : Phases := [x,w,xw,y,z,yz]
def exterior : Phases := zero :: positive
def base : CNF Nat := [[(0,false),(1,false)],[(0,false),(2,false)],[(3,false),(1,false)],[(3,false),(2,false)]]

theorem certified_exterior : ProjectedPins.run (base,7) names = some [zero,w,z,y,yz,x,xw] := by decide +kernel

private def marked (a b c d e f : Bool) : Phases :=
  [put signal a x,put signal b w,put signal c xw,put signal d y,put signal e z,put signal f yz]

private theorem pair_cases (a b c d e f : Bool) :
    pairTest (signal::names) (marked a b c d e f) (put signal (a + (b + c)) zero) = true ∨
      pairTest (signal::names) (marked a b c d e f) (put signal (d + (e + f)) zero) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

private theorem mix_left (a b c : Bool) : ∀ v ∈ signal::names,
    bit (put signal (a + (b + c)) zero) v = bit (put signal a x) v +
      (bit (put signal b w) v + bit (put signal c xw) v) := by
  intro v used
  simp only [signal,names,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide

private theorem mix_right (a b c : Bool) : ∀ v ∈ signal::names,
    bit (put signal (a + (b + c)) zero) v = bit (put signal a y) v +
      (bit (put signal b z) v + bit (put signal c yz) v) := by
  intro v used
  simp only [signal,names,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide

private theorem stamped_point (b x y z w : Bool) : Stamped (signal::names) (put signal b (point x y z w)) := by
  have raw : Stamped names (point x y z w) := by cases x <;> cases y <;> cases z <;> cases w <;> rfl
  have lifted : (signal::names).map (fun v => (v,ParityCut.setSignal signal b (bit (point x y z w)) v)) =
      put signal b (point x y z w) :=
    (stamp_setSignal (by decide) b _).trans (congrArg (put signal b) raw.symm)
  exact lifted ▸ Small.stamped_map (signal::names) (ParityCut.setSignal signal b (bit (point x y z w)))

theorem no_one_signal : ¬ ∃ g : State,Scoped g (signal::names) ∧
    ∀ p ∈ exterior,AdmitsOne signal g p ↔ p ∈ positive := by
  rintro ⟨g,scope,correct⟩
  have yes (p : Pins) (used : p ∈ positive) : AdmitsOne signal g p :=
    (correct p (List.mem_cons_of_mem _ used)).mpr used
  obtain ⟨a,ha⟩ := yes x (by simp [positive])
  obtain ⟨b,hb⟩ := yes w (by simp [positive])
  obtain ⟨c,hc⟩ := yes xw (by simp [positive])
  obtain ⟨d,hd⟩ := yes y (by simp [positive])
  obtain ⟨e,he⟩ := yes z (by simp [positive])
  obtain ⟨f,hf⟩ := yes yz (by simp [positive])
  have stamped (t : Pins) (used : t ∈ marked a b c d e f) : Stamped (signal::names) t := by
    simp only [marked,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> apply stamped_point
  have valid (t : Pins) (used : t ∈ marked a b c d e f) : accepts g.2 t = true := by
    simp only [marked,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [ha.2,hb.2,hc.2,hd.2,he.2,hf.2]
  have impossible : ¬ AdmitsOne signal g zero := by
    intro accepted
    have used := (correct zero List.mem_cons_self).mp accepted
    exact (by decide : zero ∉ positive) used
  rcases pair_cases a b c d e f with left | right
  · exact impossible ⟨_,affine_from_triple scope.1 ha.1 hb.1 hc.1 (mix_left a b c),
      binary_from_pairs (by decide) (stamped_point _ _ _ _ _) stamped scope.2 valid left⟩
  · exact impossible ⟨_,affine_from_triple scope.1 hd.1 he.1 hf.1 (mix_right d e f),
      binary_from_pairs (by decide) (stamped_point _ _ _ _ _) stamped scope.2 valid right⟩

theorem search_fails : search 7 (signal,names,exterior,positive) = none := by
  by_contra found
  have yes := Option.isSome_iff_ne_none.mpr found
  exact no_one_signal ((search_iff (fun _ used => List.mem_cons_of_mem _ used) (by decide)).mp yes)

def testState (g : State) (p : Pins) : Bool :=
  (g.1.all (fun e => affineTest (p,e))) && accepts g.2 p

theorem testState_exact (g : State) (p : Pins) : testState g p = true ↔ Admits g p := by
  simp only [testState,Admits,AffineSystem.Holds,Bool.and_eq_true,List.all_eq_true,affineTest_exact]

private def twoRows : State :=
  ([⟨[signal,0,1],false⟩,⟨[5,3,2],false⟩], [[(signal,true),(5,true)]])

private def twoTests (p : Pins) : Bool :=
  (testState twoRows (put signal true (put 5 true p)) || testState twoRows (put signal true (put 5 false p))) ||
    (testState twoRows (put signal false (put 5 true p)) || testState twoRows (put signal false (put 5 false p)))

private theorem two_classifies : exterior.all (fun p => twoTests p == positive.contains p) = true := by decide +kernel

theorem two_signals_suffice : ∃ g : State,Scoped g (signal::5::names) ∧
    ∀ p ∈ exterior,(∃ a b,Admits g (put signal a (put 5 b p))) ↔ p ∈ positive := by
  refine ⟨twoRows,?_,?_⟩
  · simp [Scoped,twoRows,signal,names]
  · intro p used
    have verdict := beq_iff_eq.mp (List.all_eq_true.mp two_classifies p used)
    rw [← List.contains_iff_mem,← verdict]
    simp [twoTests,Bool.exists_bool,testState_exact,or_comm,or_left_comm,or_assoc]

end CanonicalResidual.AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.OneSignal.Obstruction
