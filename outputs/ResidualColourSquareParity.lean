import ResidualColourLayerWindingNative
import ResidualColourLayerWindingLocal

/-! Four closed directed steps in a proper three-colouring have even sign parity. -/
namespace CanonicalResidual.ColourApexFold.SquareParity

open Cslib.Logic.PL Cslib.Complexity PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank (Mixed)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

set_option maxHeartbeats 2000000

def backwards (a b : Fin 3) : Bool := decide ((a.val + 1) % 3 ≠ b.val)

theorem backwards_reverse {a b : Fin 3} (h : a ≠ b) : backwards b a = !backwards a b := by
  revert h
  fin_cases a <;> fin_cases b <;> decide

theorem four_step_even {a b c d : Fin 3}
    (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (da : d ≠ a) :
    ([backwards a b,backwards b c,backwards c d,backwards d a] : List Bool).sum = false := by
  revert ab bc cd da
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

abbrev Square := Nat × Nat × Nat × Nat

def label (n u v : Nat) : Nat := ApexLift.label n (min u v) (max u v)

def assignment (n : Nat) (paint : Nat → Fin 3) (i : Nat) : Bool :=
  backwards (paint (i/n)) (paint (i%n))

theorem directed {n u v : Nat} (hu : u < n) (hv : v < n) {paint : Nat → Fin 3}
    (different : paint u ≠ paint v) :
    backwards (paint u) (paint v) = (assignment n paint (label n u v) ^^ decide (v < u)) := by
  rcases le_or_gt u v with first | second
  · have reads := ApexLift.label_read (u := u) hv
    simp only [label,min_eq_left first,max_eq_right first,assignment,reads.1,reads.2,
      decide_eq_false_iff_not.mpr (Nat.not_lt.mpr first),Bool.xor_false]
  · have reads := ApexLift.label_read (u := v) hu
    simp only [label,min_eq_right second.le,max_eq_left second.le,assignment,reads.1,reads.2,
      decide_eq_true_eq.mpr second,Bool.xor_true,backwards_reverse different]
    simp

def row (n : Nat) (q : Square) : AffineEquation Nat :=
  let (a,b,c,d) := q
  ⟨[label n a b,label n b c,label n c d,label n d a],
    ([decide (b < a),decide (c < b),decide (d < c),decide (a < d)] : List Bool).sum⟩

private theorem split_parity (a b c d p q r s : Bool)
    (even : ([a ^^ p,b ^^ q,c ^^ r,d ^^ s] : List Bool).sum = false) :
    ([a,b,c,d] : List Bool).sum = ([p,q,r,s] : List Bool).sum := by
  revert even
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases p <;> cases q <;> cases r <;> cases s <;> decide

theorem row_holds {g : Graph} {paint : Nat → Fin 3} (fit : Proper g paint)
    {a b c d : Nat} (ha : a ∈ g.1) (hb : b ∈ g.1) (hc : c ∈ g.1) (hd : d ∈ g.1)
    (ab : adjacent g a b = true) (bc : adjacent g b c = true)
    (cd : adjacent g c d = true) (da : adjacent g d a = true) :
    (row (ApexLift.bound g) (a,b,c,d)).Holds (assignment (ApexLift.bound g) paint) := by
  have first := fit a ha b hb ab
  have second := fit b hb c hc bc
  have third := fit c hc d hd cd
  have last := fit d hd a ha da
  have link {u v : Nat} (hu : u ∈ g.1) (hv : v ∈ g.1) (different : paint u ≠ paint v) :=
    directed (ApexLift.below_bound hu) (ApexLift.below_bound hv) different
  have even := four_step_even first second third last
  rw [link ha hb first,link hb hc second,link hc hd third,link hd ha last] at even
  exact split_parity _ _ _ _ _ _ _ _ even

def closes (g : Graph) (q : Square) : Bool :=
  let (a,b,c,d) := q
  (b < d) && b != c && c != d && adjacent g d a

def ahead (g : Graph) (src low : Nat) : List Nat := (shadows g src).filter (low < ·)

def squares (g : Graph) : List Square :=
  g.1.flatMap fun a => (ahead g a a).flatMap fun b => (ahead g b a).flatMap fun c =>
    ((ahead g c a).filter fun d => closes g (a,b,c,d)).map fun d => (a,b,c,d)

theorem square_facts {g : Graph} {a b c d : Nat} (listed : (a,b,c,d) ∈ squares g) :
    a ∈ g.1 ∧ b ∈ g.1 ∧ c ∈ g.1 ∧ d ∈ g.1 ∧
    adjacent g a b = true ∧ adjacent g b c = true ∧ adjacent g c d = true ∧ adjacent g d a = true := by
  obtain ⟨u,hu,p⟩ := List.mem_flatMap.mp listed
  obtain ⟨v,hv,p⟩ := List.mem_flatMap.mp p
  obtain ⟨w,hw,p⟩ := List.mem_flatMap.mp p
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp p
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  obtain ⟨member,test⟩ := List.mem_filter.mp hx
  have first := mem_shadows.mp (List.mem_filter.mp hv).1
  have second := mem_shadows.mp (List.mem_filter.mp hw).1
  have third := mem_shadows.mp (List.mem_filter.mp member).1
  exact ⟨hu,first.1,second.1,third.1,first.2,second.2,third.2,(Bool.and_eq_true_iff.mp test).2⟩

def system (g : Graph) : XORSAT.System := (squares g).map (row (ApexLift.bound g))

theorem system_has_model {g : Graph} (colouring : Colourable g 3) : XORSAT.Satisfiable (system g) := by
  obtain ⟨paint,proper⟩ := colouring
  refine ⟨assignment (ApexLift.bound g) paint,?_⟩
  intro e he
  obtain ⟨⟨a,b,c,d⟩,listed,rfl⟩ := List.mem_map.mp he
  obtain ⟨ha,hb,hc,hd,ab,bc,cd,da⟩ := square_facts listed
  exact row_holds proper ha hb hc hd ab bc cd da

def rejects (g : Graph) : Bool := !XORSAT.solve (system g)

theorem rejects_sound {g : Graph} (hit : rejects g = true) : ¬ Colourable g 3 := by
  intro colourable
  have yes := (XORSAT.solve_eq_true_iff _).mpr (system_has_model colourable)
  simp only [rejects,yes,Bool.not_true,Bool.false_eq_true] at hit

private theorem square_includes {g t : Graph} (vertices : g.1 ⊆ t.1)
    (edges : ∀ u v,adjacent g u v = adjacent t u v) : squares g ⊆ squares t := by
  have aheadIncludes (u v : Nat) : ahead g u v ⊆ ahead t u v := by
    intro x used
    obtain ⟨neighbor,large⟩ := List.mem_filter.mp used
    obtain ⟨present,joined⟩ := mem_shadows.mp neighbor
    exact List.mem_filter.mpr ⟨mem_shadows.mpr ⟨vertices present,(edges _ _).symm ▸ joined⟩,large⟩
  intro q used
  obtain ⟨a,ha,p⟩ := List.mem_flatMap.mp used
  obtain ⟨b,hb,p⟩ := List.mem_flatMap.mp p
  obtain ⟨c,hc,p⟩ := List.mem_flatMap.mp p
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp p
  obtain ⟨before,closed⟩ := List.mem_filter.mp hd
  exact List.mem_flatMap.mpr ⟨a,vertices ha,List.mem_flatMap.mpr ⟨b,aheadIncludes _ _ hb,
    List.mem_flatMap.mpr ⟨c,aheadIncludes _ _ hc,List.mem_map_of_mem (List.mem_filter.mpr
      ⟨aheadIncludes _ _ before,by simpa only [closes,← edges] using closed⟩)⟩⟩⟩

private theorem bound_increases {g t : Graph} (vertices : g.1 ⊆ t.1) :
    ApexLift.bound g ≤ ApexLift.bound t := by
  have limits (xs : List Nat) (initial : Nat) (prior : initial < ApexLift.bound t)
      (all : xs ⊆ t.1) : xs.foldl max initial < ApexLift.bound t := by
    induction xs generalizing initial with
    | nil => exact prior
    | cons x xs ih =>
      exact ih _ (max_lt prior (ApexLift.below_bound (all List.mem_cons_self)))
        (fun _ used => all (List.mem_cons_of_mem _ used))
  exact limits g.1 0 (Nat.zero_lt_succ _) vertices

theorem rejects_same_graph {g t : Graph} (vertices : ∀ u,u ∈ g.1 ↔ u ∈ t.1)
    (edges : ∀ u v,adjacent g u v = adjacent t u v) : rejects g = rejects t := by
  have incl : g.1 ⊆ t.1 := fun v used => (vertices v).mp used
  have excl : t.1 ⊆ g.1 := fun v used => (vertices v).mpr used
  have ceilings := le_antisymm (bound_increases incl) (bound_increases excl)
  have looks : ∀ q,q ∈ squares g ↔ q ∈ squares t :=
    fun _ => ⟨fun used => square_includes incl edges used,
      fun used => square_includes excl (fun u v => (edges u v).symm) used⟩
  have rows : ∀ e,e ∈ system g ↔ e ∈ system t := by
    intro e
    simp only [system,List.mem_map,ceilings,looks]
  have exactSat : XORSAT.Satisfiable (system g) ↔ XORSAT.Satisfiable (system t) := by
    apply exists_congr
    intro f
    exact ⟨fun model e he => model e ((rows e).mpr he),fun model e he => model e ((rows e).mp he)⟩
  have eq := Bool.eq_iff_iff.mpr (((XORSAT.solve_eq_true_iff _).trans exactSat).trans
    (XORSAT.solve_eq_true_iff _).symm)
  simp only [rejects,eq]

def attempt (s : Mixed) : Option Bool :=
  match readGraph s with
  | some g => if rejects g then some false else none
  | none => none

theorem attempt_exact {s : Mixed} {b : Bool} (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  unfold attempt at hit
  cases found : readGraph s with
  | none => simp [found] at hit
  | some g =>
    cases bad : rejects g
    · simp [found,bad] at hit
    · have no : b = false := by simpa [found,bad] using hit.symm
      subst b
      exact iff_of_false Bool.false_ne_true (fun sat => rejects_sound bad ((read_graph_exact found).mp sat))

def solveCNF (rank cap held width : Nat) (f : CNF Nat) : Option Bool :=
  (attempt (Raw.decode f)).orElse fun _ => LayerWinding.solveCNF rank cap held width f

theorem solve_cnf_exact {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (hit : solveCNF rank cap held width f = some b) : b = true ↔ f.Satisfiable := by
  rw [solveCNF] at hit
  cases direct : attempt (Raw.decode f) with
  | none =>
    rw [direct,Option.orElse_none] at hit
    exact LayerWinding.solve_cnf_exact hit
  | some d =>
    rw [direct,Option.orElse_some,Option.some.injEq] at hit
    subst d
    exact (attempt_exact direct).trans (Raw.decode_sat f)

theorem solve_cnf_retains {rank cap held width : Nat} {f : CNF Nat} {b : Bool}
    (prior : LayerWinding.solveCNF rank cap held width f = some b) :
    solveCNF rank cap held width f = some b := by
  rw [solveCNF]
  cases direct : attempt (Raw.decode f) with
  | none => exact prior
  | some a =>
    have agrees : a = true ↔ b = true :=
      ((attempt_exact direct).trans (Raw.decode_sat f)).trans (LayerWinding.solve_cnf_exact prior).symm
    exact congrArg some (Bool.eq_iff_iff.mpr agrees)

end CanonicalResidual.ColourApexFold.SquareParity
