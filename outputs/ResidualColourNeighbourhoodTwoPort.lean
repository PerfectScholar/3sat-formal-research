import ResidualColourNeighbourhoodComponentNative
import ResidualColourTwoPortDiscoveryNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodTwoPort

open Cslib.Logic.PL
open ColourApexFold
open ColourApexFold.SquareParityPadding (Scoped)
open ColourApexFold.OnePortPeel (induced_scope)
open ColourApexFold.PairQuotient (Feasible)
open ColourApexFold.TwoPortProjection
open ColourApexFold.TwoPortProjection.Discovery (component mem_component component_enclosed)

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

abbrev Local := Graph × Edge

def localGraph (p : Proposal) : Local := (interior p.1 p.2.1 p.2.2,p.2.1)

def impose (p : Local) (same : Bool) : Graph :=
  PairQuotient.normalize (if same then PairQuotient.identify p.1 p.2 else PairQuotient.addEdge p.1 p.2)

theorem impose_exact {p : Proposal} (closed : Enclosed p.1 p.2.1 p.2.2) (same : Bool) :
    Colourable (impose (localGraph p) same) 3 ↔ Phase p.1 p.2.1 p.2.2 same := by
  let h := interior p.1 p.2.1 p.2.2
  let e := p.2.1
  have first : e.1 ∈ h.1 := interior_member.mpr (.inl rfl)
  have last : e.2 ∈ h.1 := interior_member.mpr (.inr (.inl rfl))
  have scope : Scoped h := induced_scope _ _
  have orbit (a : Nat → Fin 3) (proper : ColourApexFold.Proper h a) :
      Phase p.1 e p.2.2 (decide (a e.1 = a e.2)) :=
    (phase_orbit p.1 e p.2.2 (a e.1) (a e.2)).mpr ⟨a,proper,rfl,rfl⟩
  cases same with
  | false =>
    change Colourable (PairQuotient.normalize (PairQuotient.addEdge h e)) 3 ↔ Phase p.1 e p.2.2 false
    rw [PairQuotient.normalize_exact,PairQuotient.add_exact first last]
    refine ⟨fun ⟨a,fit,diff⟩ => ?_,fun ⟨a,fit,left,right⟩ => ?_⟩
    · simpa only [decide_eq_false_iff_not.mpr diff] using orbit a fit
    · exact ⟨a,fit,fun eq => (by decide : (0 : Fin 3) ≠ 1) (left.symm.trans (eq.trans right))⟩
  | true =>
    change Colourable (PairQuotient.normalize (PairQuotient.identify h e)) 3 ↔ Phase p.1 e p.2.2 true
    rw [PairQuotient.normalize_exact,PairQuotient.identify_exact scope first closed.distinct]
    refine ⟨fun ⟨a,fit,eq⟩ => ?_,fun ⟨a,fit,left,right⟩ => ⟨a,fit,left.trans right.symm⟩⟩
    simpa only [eq,decide_true] using orbit a fit

def solvePhase (cap : Nat) (p : Local) (same : Bool) : Option Bool :=
  if same && adjacent p.1 p.2.1 p.2.2 then some false else NeighbourhoodThird.solveGraph cap (impose p same)

theorem solve_phase_exact (cap : Nat) {p : Proposal} (closed : Enclosed p.1 p.2.1 p.2.2)
    {same answer : Bool} (hit : solvePhase cap (localGraph p) same = some answer) :
    answer = true ↔ Phase p.1 p.2.1 p.2.2 same := by
  let q := localGraph p
  by_cases conflict : (same && adjacent q.1 q.2.1 q.2.2) = true
  · have ⟨sameTrue,edge⟩ := Bool.and_eq_true_iff.mp conflict
    change (if (same && adjacent q.1 q.2.1 q.2.2) = true then some false
      else NeighbourhoodThird.solveGraph cap (impose q same)) = some answer at hit
    rw [ite_eq_left conflict] at hit
    rw [← Option.some.inj hit]
    refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨paint,fit,first,last⟩
    have equal : paint q.2.1 = paint q.2.2 := by
      change paint p.2.1.1 = paint p.2.1.2
      rw [first,last,sameTrue]
      rfl
    exact fit _ (interior_member.mpr (.inl rfl)) _ (interior_member.mpr (.inr (.inl rfl))) edge equal
  · have result : NeighbourhoodThird.solveGraph cap (impose q same) = some answer := by
      change (if (same && adjacent q.1 q.2.1 q.2.2) = true then some false
        else NeighbourhoodThird.solveGraph cap (impose q same)) = some answer at hit
      rwa [ite_eq_right conflict] at hit
    exact (NeighbourhoodThird.solve_graph_exact cap (PairQuotient.normalize_scoped _) result).trans
      (impose_exact closed same)

def phaseTable (cap : Nat) (p : Local) : Option (Bool × Bool) :=
  (solvePhase cap p true).bind fun equal =>
    (solvePhase cap p false).map fun different => (equal,different)

theorem phase_table_reads {cap : Nat} {p : Local} {equal different : Bool}
    (found : phaseTable cap p = some (equal,different)) :
    solvePhase cap p true = some equal ∧ solvePhase cap p false = some different := by
  unfold phaseTable at found
  obtain ⟨same,hit,rest⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨apart,hit',eq⟩ := Option.map_eq_some_iff.mp rest
  cases eq
  exact ⟨hit,hit'⟩

/-- An absent outer option means that a phase is unresolved. An absent inner graph means UNSAT. -/
def project (cap : Nat) (p : Proposal) : Option (Option Graph) :=
  (phaseTable cap (localGraph p)).map fun t => rewrite p.1 p.2.1 p.2.2 t.1 t.2

private theorem project_read {cap : Nat} {p : Proposal} {out : Option Graph}
    (found : project cap p = some out) : ∃ (equal different : Bool),
      phaseTable cap (localGraph p) = some (equal,different) ∧ out = rewrite p.1 p.2.1 p.2.2 equal different := by
  obtain ⟨⟨same,diff⟩,reported,eq⟩ := Option.map_eq_some_iff.mp found
  exact ⟨same,diff,reported,eq.symm⟩

theorem project_exact {cap : Nat} {p : Proposal} (closed : Enclosed p.1 p.2.1 p.2.2)
    {out : Option Graph} (found : project cap p = some out) : Feasible out ↔ Colourable p.1 3 := by
  obtain ⟨equal,different,reported,rfl⟩ := project_read found
  have hits := phase_table_reads reported
  exact rewrite_exact closed (solve_phase_exact cap closed hits.1) (solve_phase_exact cap closed hits.2)

def atCut (cap : Nat) (q : Discovery.Cut) : Option (Option Graph) :=
  (NeighbourhoodComponent.regions (Discovery.frame q)).findSome? fun r => project cap (q.1,q.2,r)

def locate (cap : Nat) (g : Graph) : Option (Option Graph) :=
  (Discovery.pairs g).findSome? fun e => atCut cap (g,e)

theorem listed_piece {g : Graph} {e : Edge} (used : e ∈ Discovery.pairs g)
    {r : List Nat} (listed : r ∈ NeighbourhoodComponent.regions (Discovery.frame (g,e))) :
    Enclosed g e r ∧ r ≠ [] := by
  have live := Discovery.mem_pairs.mp used
  rw [NeighbourhoodComponent.regions_eq_flood] at listed
  obtain ⟨seed,present,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
  have seedIn : seed ∈ component (Discovery.frame (g,e),seed) := mem_component.mpr ⟨present,.refl⟩
  exact ⟨component_enclosed (q := (g,e)) (seed := seed) live.1 live.2.1 live.2.2.ne,List.ne_nil_of_mem seedIn⟩

theorem locate_read {cap : Nat} {g : Graph} {out : Option Graph} (found : locate cap g = some out) :
    ∃ e r, Enclosed g e r ∧ r ≠ [] ∧ project cap (g,e,r) = some out := by
  obtain ⟨e,used,test⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨r,listed,hit⟩ := List.exists_of_findSome?_eq_some test
  obtain ⟨closed,nonempty⟩ := listed_piece used listed
  exact ⟨e,r,closed,nonempty,hit⟩

theorem locate_complete {cap : Nat} {g : Graph} {e : Edge} (used : e ∈ Discovery.pairs g)
    {r : List Nat} (listed : r ∈ NeighbourhoodComponent.regions (Discovery.frame (g,e)))
    {out : Option Graph} (found : project cap (g,e,r) = some out) : locate cap g ≠ none := by
  intro absent
  have noCut := List.findSome?_eq_none_iff.mp absent e used
  have noPiece := List.findSome?_eq_none_iff.mp noCut r listed
  rw [found] at noPiece
  contradiction

private theorem rewrite_progress {g h : Graph} {e : Edge} {r : List Nat} (closed : Enclosed g e r)
    (nonempty : r ≠ []) {equal different : Bool} (found : rewrite g e r equal different = some h) :
    h.1.Sublist g.1 ∧ h.2.Sublist (PairQuotient.pool h.1) ∧ h.1.length < g.1.length := by
  let outer := exterior g r
  have outerSub : outer.1.Sublist g.1 := List.filter_sublist
  obtain ⟨v,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  have strict : outer.1.length < g.1.length := by
    by_contra! full
    have same := outerSub.eq_of_length_le full
    exact (exterior_member.mp (show v ∈ outer.1 from same.symm ▸ closed.contained used)).2 used
  cases equal <;> cases different <;> simp only [rewrite,Bool.false_eq_true,ite_false,ite_true] at found
  · contradiction
  · obtain rfl := (Option.some.inj found).symm
    exact ⟨outerSub,PairQuotient.normalize_edges _,strict⟩
  · obtain rfl := (Option.some.inj found).symm
    have kept : (PairQuotient.identify outer e).1.Sublist outer.1 := List.filter_sublist
    exact ⟨kept.trans outerSub,PairQuotient.normalize_edges _,kept.length_le.trans_lt strict⟩
  · obtain rfl := (Option.some.inj found).symm
    exact ⟨outerSub,PairQuotient.normalize_edges _,strict⟩

theorem locate_exact {cap : Nat} {g : Graph} {out : Option Graph} (found : locate cap g = some out) :
    Feasible out ↔ Colourable g 3 := by
  obtain ⟨_,_,closed,_,reported⟩ := locate_read found
  exact project_exact closed reported

theorem locate_progress {cap : Nat} {g h : Graph} (found : locate cap g = some (some h)) :
    h.1.Sublist g.1 ∧ h.2.Sublist (PairQuotient.pool h.1) ∧ h.1.length < g.1.length := by
  obtain ⟨_,_,closed,nonempty,reported⟩ := locate_read found
  obtain ⟨_,_,_,eq⟩ := project_read reported
  exact rewrite_progress closed nonempty eq.symm

def advance (cap : Nat) (s : Option Graph) : Option Graph :=
  s.bind fun g => (locate cap g).getD (some g)

theorem advance_exact (cap : Nat) (s : Option Graph) : Feasible (advance cap s) ↔ Feasible s := by
  cases s with
  | none => rfl
  | some g =>
    cases hit : locate cap g with
    | none => simp only [advance,Option.bind_some,hit,Option.getD_none]
    | some h => simpa only [advance,Option.bind_some,hit,Option.getD_some,Feasible,Option.elim_some] using locate_exact hit

theorem advance_within {cap : Nat} {original : Graph} {s : Option Graph} (within : PairQuotient.Within original s) :
    PairQuotient.Within original (advance cap s) := by
  intro h found
  cases s with
  | none => contradiction
  | some g =>
    obtain ⟨names,edges⟩ := within g rfl
    cases checked : locate cap g with
    | none =>
      cases (show some g = some h by simpa only [advance,Option.bind_some,checked,Option.getD_none] using found)
      exact ⟨names,edges⟩
    | some out =>
      have eq : out = some h := by simpa only [advance,Option.bind_some,checked,Option.getD_some] using found
      obtain ⟨kept,left,_⟩ := locate_progress (eq ▸ checked)
      exact ⟨kept.trans names,left.trans (PairQuotient.pool_sublist (kept.trans names))⟩

def fuel (g : Graph) : Nat := g.1.length + 1

def run (cap : Nat) (g : Graph) : Option Graph :=
  (advance cap)^[fuel g] (some (PairQuotient.normalize g))

theorem run_scoped {cap : Nat} {g h : Graph} (found : run cap g = some h) : Scoped h := by
  have steps (i : Nat) (t : Graph) :
      (advance cap)^[i] (some (PairQuotient.normalize g)) = some t → Scoped t := by
    induction i generalizing t with
    | zero =>
      intro eq
      obtain rfl := Option.some.inj eq
      exact PairQuotient.normalize_scoped g
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      intro done
      cases state : (advance cap)^[i] (some (PairQuotient.normalize g)) with
      | none =>
        simp only [state,advance,Option.bind_none] at done
        contradiction
      | some current =>
        rw [state] at done
        cases checked : locate cap current with
        | none =>
          have eq : some current = some t := by simpa only [advance,Option.bind_some,checked,Option.getD_none] using done
          rw [← Option.some.inj eq]
          exact ih _ state
        | some out =>
          have eq : out = some t := by simpa only [advance,Option.bind_some,checked,Option.getD_some] using done
          intro e used
          have endpoints := PairQuotient.mem_pool.mp ((locate_progress (eq ▸ checked)).2.1.subset used)
          exact ⟨endpoints.1,endpoints.2.1⟩
  exact steps (fuel g) h found

theorem run_exact (cap : Nat) (g : Graph) : Feasible (run cap g) ↔ Colourable g 3 := by
  have steps (i : Nat) : Feasible ((advance cap)^[i] (some (PairQuotient.normalize g))) ↔
      Colourable g 3 := by
    induction i with
    | zero => exact PairQuotient.normalize_exact g 3
    | succ i ih => rw [Function.iterate_succ_apply']; exact (advance_exact cap _).trans ih
  exact steps (fuel g)

private theorem stable_after (cap n : Nat) (s : Option Graph) (budget : ∀ h, s = some h → h.1.length < n) :
    advance cap ((advance cap)^[n] s) = (advance cap)^[n] s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | none => rfl
    | some g => exact (Nat.not_lt_zero _ (budget g rfl)).elim
  | succ n ih =>
    by_cases fixed : advance cap s = s
    · rw [Function.iterate_fixed fixed,fixed]
    rw [Function.iterate_succ_apply]
    apply ih
    intro h done
    cases s with
    | none => contradiction
    | some g =>
      cases found : locate cap g with
      | none => exact (fixed (by simp only [advance,Option.bind_some,found,Option.getD_none])).elim
      | some out =>
        have eq : out = some h := by simpa only [advance,Option.bind_some,found,Option.getD_some] using done
        have smaller := (locate_progress (eq ▸ found)).2.2
        have original := budget g rfl
        omega

theorem run_fixed {cap : Nat} {g h : Graph} (found : run cap g = some h) : locate cap h = none := by
  have fixed := stable_after cap (fuel g) (some (PairQuotient.normalize g)) (fun t eq => by
    cases eq
    exact Nat.lt_succ_self _)
  change advance cap (run cap g) = run cap g at fixed
  rw [found] at fixed
  cases checked : locate cap h with
  | none => rfl
  | some out =>
    have eq : out = some h := by simpa only [advance,Option.bind_some,checked,Option.getD_some] using fixed
    exact (Nat.lt_irrefl _ (locate_progress (eq ▸ checked)).2.2).elim

#print axioms impose_exact
#print axioms project_exact
#print axioms locate_complete
#print axioms locate_progress
#print axioms run_exact
#print axioms run_fixed

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodTwoPort
