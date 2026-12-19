import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornShortCycles

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.ShortCycles

open Cslib.Logic.PL Cslib.Complexity
open ColourApexFold (Edge ShortCycleFree adjacent adjacent_iff)
open ColourApexFold.TwoPortProjection.Discovery (neighbours)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def Original (g : ColourGraph) (t : Test) : Prop :=
  if t.1 then Link g t.2.1 t.2.2 else t.2.1 = t.2.2

theorem reads_original {g : ColourGraph} (r : Relations g) {t : Test} (trueBefore : Original g t) :
    reads r (atomOf t) = true := by
  rcases t with ⟨kind,u,v⟩
  cases kind
  · have eq : u = v := trueBefore
    exact (reads_same r u v).mpr (eq ▸ r.refl u)
  · exact (reads_diff r u v).mpr (r.source trueBefore)

theorem reads_base {g : ColourGraph} (free : ShortCycleFree g) (t : Test) :
    reads (baseRelations free) (atomOf t) = true ↔ Original g t := by
  rcases t with ⟨kind,u,v⟩
  cases kind
  · exact reads_same (baseRelations free) u v
  · exact reads_diff (baseRelations free) u v

theorem round_formula_model {g : ColourGraph} (r : Relations g) {ts : List Test}
    (before : ∀ t ∈ ts,Original g t) : (formula (setup g,ts)).eval (reads r) = true :=
  formula_eval.mpr ⟨reads_board r,fun t yes => reads_original r (before t yes)⟩

theorem opposite_trial_survives {g : ColourGraph} (free : ShortCycleFree g) {ts : List Test}
    (before : ∀ t ∈ ts,Original g t) {t : Test} (new : ¬ Original g t) :
    HornSAT.solve (negateTest (formula (setup g,ts)) t) = true := by
  have yes {key : Test} (r : Relations g) (test : reads r (atomOf (other key)) = true) :
      HornSAT.solve (negateTest (formula (setup g,ts)) key) = true :=
    (HornSAT.solve_eq_true_iff _).mpr ⟨negate_horn (formula_horn (board_horn g)) key,
      ⟨reads r,negate_eval.mpr ⟨test,round_formula_model r before⟩⟩⟩
  rcases t with ⟨kind,u,v⟩
  cases kind
  · have distinct : u ≠ v := new
    let r := newDifference free (e := (u,v)) distinct
    exact yes r ((reads_diff r u v).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)))
  · have missing : adjacent g u v = false := Bool.eq_false_iff.mpr new
    let r := newEquality free (e := (u,v)) missing
    exact yes r ((reads_same r u v).mpr (Or.inr ⟨Or.inl rfl,Or.inr rfl⟩))

theorem rounds_only_original {g : ColourGraph} (free : ShortCycleFree g) (n : Nat) :
    ∀ t ∈ rounds (setup g) n,Original g t := by
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    rw [rounds,Function.iterate_succ_apply']
    intro t used
    change t ∈ step (setup g,rounds (setup g) n) at used
    simp only [step] at used
    split at used
    · have check := (List.mem_filter.mp used).2
      rcases Bool.or_eq_true_iff.mp check with before | reject
      · exact ih t (List.contains_iff_mem.mp before)
      · by_contra novel
        have ok := opposite_trial_survives free ih novel
        change (!(HornSAT.solve (negateTest (formula (setup g,rounds (setup g) n)) t))) = true at reject
        rw [ok] at reject
        cases reject
    · exact ih t used

theorem finish_keeps_base_model {g : ColourGraph} (free : ShortCycleFree g) :
    (finish g).eval (reads (baseRelations free)) = true :=
  round_formula_model _ (rounds_only_original free _)

theorem finish_accepts {g : ColourGraph} (free : ShortCycleFree g) :
    HornSAT.solve (finish g) = true :=
  (HornSAT.solve_eq_true_iff _).mpr ⟨finish_horn g,reads (baseRelations free),finish_keeps_base_model free⟩

theorem known_only_original {g : ColourGraph} (free : ShortCycleFree g) {t : Test}
    (known : (knownFacts (finish g)).contains (atomOf t) = true) : Original g t := by
  have below := HornSAT.assignment_le_of_eval (finish_horn g) (finish_keeps_base_model free) (atomOf t)
  change HornSAT.assignment (finish g) (atomOf t) = true at known
  rw [known] at below
  apply (reads_base free t).mp
  cases v : reads (baseRelations free) (atomOf t) with
  | false => exact ((by decide : ¬ true ≤ false) (v ▸ below)).elim
  | true => rfl

theorem representatives_identical {g : ColourGraph} (free : ShortCycleFree g) (v : Nat) :
    representative g (knownFacts (finish g)) v = v := by
  unfold representative
  cases found : g.1.find? (fun u => (knownFacts (finish g)).contains (atom false u v)) with
  | none => rfl
  | some u =>
    have picked := List.find?_some found
    exact known_only_original free (t := (false,(u,v))) picked

theorem transfer_layout {g : ColourGraph} (free : ShortCycleFree g) :
    transfer g (knownFacts (finish g)) = (g.1.dedup,g.2 ++ extraEdges g (knownFacts (finish g))) := by
  have rep : representative g (knownFacts (finish g)) = id := funext (representatives_identical free)
  unfold transfer
  rw [rep]
  simp

theorem reduces_to_original_relations {g : ColourGraph} (free : ShortCycleFree g) :
    ∃ h, reduce g = some h ∧ h.1 = g.1.dedup ∧ ∀ u v,adjacent h u v = adjacent g u v := by
  refine ⟨(g.1.dedup,g.2 ++ extraEdges g (knownFacts (finish g))),?_,rfl,?_⟩
  · simp only [reduce,finish_accepts free,ite_true,transfer_layout free]
  · intro u v
    apply Bool.eq_iff_iff.mpr
    simp only [adjacent_iff,List.mem_append]
    have present {x y : Nat} (used : (x,y) ∈ extraEdges g (knownFacts (finish g))) :
        (x,y) ∈ g.2 ∨ (y,x) ∈ g.2 := by
      have flag := (List.mem_filter.mp used).2
      have ordinary := known_only_original free (t := (true,(x,y))) flag
      exact adjacent_iff.mp ordinary
    exact ⟨fun h => h.elim (fun f => f.elim Or.inl present)
      (fun r => r.elim Or.inr (fun extra => (present extra).symm)),
      fun h => h.elim (fun f => Or.inl (Or.inl f)) (fun r => Or.inr (Or.inl r))⟩

theorem reduced_neighbours {g h : ColourGraph} (free : ShortCycleFree g)
    (hit : reduce g = some h) (v : Nat) : neighbours h v = neighbours g v := by
  obtain ⟨out,exactOut,names,links⟩ := reduces_to_original_relations free
  have eq := Option.some.inj (hit.symm.trans exactOut)
  subst out
  unfold neighbours
  rw [names,List.dedup_idem]
  apply List.filter_congr
  intro u _
  rw [links]

theorem reduction_keeps_short_cycles {g h : ColourGraph} (free : ShortCycleFree g)
    (hit : reduce g = some h) : ShortCycleFree h := by
  obtain ⟨out,exactOut,_,links⟩ := reduces_to_original_relations free
  have eq := Option.some.inj (hit.symm.trans exactOut)
  subst out
  have noLoops (u : Nat) : adjacent h u u = false := by
    rw [links]
    exact Bool.eq_false_iff.mpr (fun yes => link_ne free yes rfl)
  refine ⟨?_,?_,?_⟩
  · intro ⟨u,v⟩ edge same
    change u = v at same
    subst v
    exact Bool.noConfusion ((noLoops u).symm.trans (adjacent_iff.mpr (Or.inl edge)))
  · intro a b c ab bc ca
    simp only [links] at ab bc ca
    exact free.noTriangle ab bc ca
  · intro a b c d ac bd ab bc cd da
    simp only [links] at ab bc cd da
    exact free.noSquare ac bd ab bc cd da

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.ShortCycles
