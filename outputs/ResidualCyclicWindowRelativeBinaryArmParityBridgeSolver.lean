
import ResidualCyclicWindowRelativeBinaryArmParityBridge

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open CanonicalResidual.PinSummary.ExteriorScope
open PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open TwoTerminal (Names mem_local)

set_option maxHeartbeats 3500000
set_option maxRecDepth 15500

abbrev Menu := Bool × Bool
abbrev Reply := Option Bool × Option Bool

def reads (m : Menu) (b : Bool) : Bool := if b then m.2 else m.1

def singletonZero : Menu := (true,false)

def convolve (l r : Menu) : Menu :=
  ((l.1 && r.1) || (l.2 && r.2), (l.1 && r.2) || (l.2 && r.1))

def aggregate (ms : List Menu) : Menu := ms.foldl convolve singletonZero

private theorem unitL : ∀ m, convolve singletonZero m = m := by decide
private theorem unitR : ∀ m, convolve m singletonZero = m := by decide

private theorem assoc : ∀ l m r, convolve (convolve l m) r = convolve l (convolve m r) := by decide

private theorem convolve_exact : ∀ l r t, reads (convolve l r) t = true ↔
    ∃ x y : Bool, reads l x = true ∧ reads r y = true ∧ x+y=t := by decide

private theorem fold_init (p : Menu) (ms : List Menu) :
    ms.foldl convolve p = convolve p (aggregate ms) := by
  induction ms generalizing p with
  | nil => exact (unitR p).symm
  | cons x xs ih =>
    unfold aggregate
    simp only [List.foldl_cons,unitL]
    rw [ih (convolve p x), ih x, assoc]

private theorem aggregate_cons (m : Menu) (ms : List Menu) :
    aggregate (m::ms) = convolve m (aggregate ms) := by
  change ms.foldl convolve (convolve singletonZero m) = _
  rw [unitL,fold_init]

theorem aggregate_exact (gs : List Names) (menu : Names → Menu) (want : Bool) (distinct : gs.Nodup) :
    reads (aggregate (gs.map menu)) want = true ↔
      ∃ bits : Names → Bool, (∀ g ∈ gs, reads (menu g) (bits g) = true) ∧
        (gs.map bits).sum = want := by
  induction gs generalizing want with
  | nil => cases want <;> simp [aggregate,reads,singletonZero,Bool.zero_eq_false]
  | cons g gs ih =>
    obtain ⟨unseen,tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons,aggregate_cons,convolve_exact]
    constructor
    · rintro ⟨l,r,cl,cr,last⟩
      obtain ⟨bits,each,tally⟩ := (ih r tail).mp cr
      let joined (h : Names) := if h = g then l else bits h
      have same : gs.map joined = gs.map bits := by
        apply List.map_congr_left
        intro h hh
        have off : h ≠ g := fun e => unseen (e ▸ hh)
        simp [joined,off]
      refine ⟨joined,fun h hh => ?_,?_⟩
      · rcases List.mem_cons.mp hh with rfl | listed
        · simpa [joined] using cl
        · have off : h ≠ g := fun e => unseen (e ▸ listed)
          simpa [joined,off] using each h listed
      · rw [List.map_cons,List.sum_cons,same,tally]
        simpa [joined] using last
    · rintro ⟨bits,each,tally⟩
      refine ⟨bits g,(gs.map bits).sum,each _ List.mem_cons_self,?_,?_⟩
      · exact (ih _ tail).mpr ⟨bits,fun h hh => each h (List.mem_cons_of_mem _ hh),rfl⟩
      · exact tally

def lower (r : Reply) : Menu := (r.1 == some true,r.2 == some true)
def upper (r : Reply) : Menu := (r.1 != some false,r.2 != some false)

def verdict (want : Bool) (xs : List Reply) : Option Bool :=
  if reads (aggregate (xs.map lower)) want then some true
  else if reads (aggregate (xs.map upper)) want then none else some false

def localReply (cap : Nat) (q : State) (e : Eqn) (g : Names) : Reply :=
  (Component.solvePieces cap (ask (Joint.packet q g) (mask e g) false),
    Component.solvePieces cap (ask (Joint.packet q g) (mask e g) true))

def supportCount (e : Eqn) (gs : List Names) : Nat :=
  (gs.filter fun g => !(mask e g).isEmpty).length

def constantOK (q : State) : Bool :=
  let p := Joint.nullary q
  XORSAT.solve p.1 && p.2.isEmpty

theorem constant_exact (q : State) : constantOK q = true ↔ Satisfiable (Joint.nullary q) := by
  simp only [constantOK,Bool.and_eq_true,XORSAT.solve_eq_true_iff,List.isEmpty_iff]
  constructor
  · rintro ⟨⟨a,h⟩,empty⟩
    exact ⟨a,h,by simp [empty]⟩
  · rintro ⟨a,h,sat⟩
    refine ⟨⟨a,h⟩,?_⟩
    by_contra has
    obtain ⟨c,member⟩ := List.exists_mem_of_ne_nil _ has
    have blank : c = [] := List.isEmpty_iff.mp (List.mem_filter.mp member).2
    have yes := (CNF.eval_eq_true_iff ..).mp sat c member
    simp [blank] at yes

private theorem piece_short {s : State} {e : Eqn} (width : ∀ r ∈ s.2, r.length ≤ 2)
    (g : Names) (b : Bool) : ∀ r ∈ (ask (Joint.packet (without s e) g) (mask e g) b).2, r.length ≤ 2 := by
  intro r hr
  have got : r ∈ (without s e).2 := (mem_local.mp hr).1
  rcases List.mem_append.mp got with prior | marked
  · exact width r prior
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp marked
    exact le_rfl

private theorem local_lower {cap : Nat} {s : State} {e : Eqn} {b : Bool} (g : Names)
    (width : ∀ r ∈ s.2, r.length ≤ 2)
    (yes : reads (lower (localReply cap (without s e) e g)) b = true) :
    Satisfiable (ask (Joint.packet (without s e) g) (mask e g) b) := by
  cases b <;> exact (Component.solvePieces_exact (piece_short width g _) (beq_iff_eq.mp yes)).mp rfl

private theorem local_upper {cap : Nat} {s : State} {e : Eqn} {b : Bool} (g : Names)
    (width : ∀ r ∈ s.2, r.length ≤ 2)
    (model : Satisfiable (ask (Joint.packet (without s e) g) (mask e g) b)) :
    reads (upper (localReply cap (without s e) e g)) b = true := by
  have noFalse : Component.solvePieces cap (ask (Joint.packet (without s e) g) (mask e g) b) ≠ some false := by
    intro wrong
    exact Bool.noConfusion ((Component.solvePieces_exact (piece_short width g b) wrong).mpr model)
  cases b <;> simpa [reads,upper,localReply,ne_eq] using noFalse

def tryRow (cap : Nat) (s : State) (e : Eqn) : Option Bool :=
  let q := without s e
  let gs := Joint.groups q
  if 2 ≤ supportCount e gs then
    if constantOK q then verdict e.rhs (gs.map (localReply cap q e)) else some false
  else none


theorem verdict_ready (want : Bool) (xs : List Reply)
    (ready : ∀ r ∈ xs,r.1.isSome = true ∧ r.2.isSome = true) :
    (verdict want xs).isSome = true := by
  have same : xs.map lower = xs.map upper := by
    apply List.map_congr_left
    intro r used
    obtain ⟨l,r⟩ := r
    have both := ready (l,r) used
    rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [lower,upper]
  cases ready : reads (aggregate (xs.map upper)) want <;> simp [verdict,same,ready]

theorem tryRow_ready {cap : Nat} {s : State} {e : Eqn}
    (split : 2 ≤ supportCount e (Joint.groups (without s e)))
    (available : ∀ g ∈ Joint.groups (without s e),
      (localReply cap (without s e) e g).1.isSome = true ∧
        (localReply cap (without s e) e g).2.isSome = true) :
    (tryRow cap s e).isSome = true := by
  have decided := verdict_ready e.rhs
    ((Joint.groups (without s e)).map (localReply cap (without s e) e)) (by
      intro r seen
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp seen
      exact available g hg)
  cases check : constantOK (without s e) <;> simp [tryRow,split,check,decided]

theorem tryRow_exact {cap : Nat} {s : State} {e : Eqn} {b : Bool}
    (used : e ∈ s.1) (width : ∀ r ∈ s.2, r.length ≤ 2)
    (hit : tryRow cap s e = some b) : b = true ↔ Satisfiable s := by
  let q := without s e
  let gs := Joint.groups q
  let f := localReply cap q e
  have exactPlan := local_plan_exact used
  by_cases split : 2 ≤ supportCount e gs
  · by_cases clean : constantOK q = true
    · have out : verdict e.rhs (gs.map f) = some b := by
        simpa [tryRow,split,clean,q,gs,f] using hit
      simp only [verdict,List.map_map,Function.comp_def] at out
      split at out
      · rename_i yes
        have claim : b = true := (Option.some.inj out).symm
        subst b
        obtain ⟨bits,lowerOK,tally⟩ := (aggregate_exact gs (fun g => lower (f g)) e.rhs (groups_nodup q)).mp yes
        exact iff_of_true rfl (exactPlan.mpr ⟨(constant_exact q).mp clean, bits,
          fun g hg => local_lower g width (lowerOK g hg),tally⟩)
      · split at out
        · simp at out
        · rename_i denied
          have claim : b = false := (Option.some.inj out).symm
          subst b
          refine iff_of_false Bool.false_ne_true ?_
          intro model
          obtain ⟨_,bits,available,tally⟩ := exactPlan.mp model
          exact denied ((aggregate_exact gs (fun g => upper (f g)) e.rhs (groups_nodup q)).mpr
            ⟨bits,fun g hg => local_upper g width (available g hg),tally⟩)
    · have claim : false = b := by simpa [tryRow,split,clean,q,gs] using hit
      subst b
      exact iff_of_false Bool.false_ne_true fun model => clean ((constant_exact q).mpr (exactPlan.mp model).1)
  · simp [tryRow,split,q,gs] at hit

def shortRow (e : Eqn) : Bool := decide (e.vars.length ≤ 2)

def rowOrder (g : Rows) : Rows := g.filter shortRow ++ g.filter (fun e => !shortRow e)

theorem mem_rowOrder (g : Rows) (e : Eqn) : e ∈ rowOrder g ↔ e ∈ g := by
  cases hit : shortRow e <;> simp [rowOrder,hit]

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  let q := Joint.normalized s
  (rowOrder q.1).findSome? (tryRow cap q)

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool} (width : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : solveResidual cap s = some b) : b = true ↔ Satisfiable s := by
  obtain ⟨e,used,out⟩ := List.exists_of_findSome?_eq_some hit
  exact (tryRow_exact ((mem_rowOrder ..).mp used) width out).trans (Joint.normalized_sat s)

def branch (cap n : Nat) (phase : Bool) (g : Rows) : Option Bool :=
  solveResidual cap (reduced n phase g)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if recognized s then
    let n := Boundary.header s
    let first := branch cap n false s.1
    if first == some true then some true else merge (first,branch cap n true s.1)
  else none

theorem attempt_eq_merge (cap : Nat) (s : State) :
    attempt cap s = if recognized s then
      merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
    else none := by
  by_cases yes : recognized s = true
  · cases first : branch cap (Boundary.header s) false s.1 with
    | none => simp [attempt,yes,first]
    | some b => cases b <;> simp [attempt,yes,first,merge]
  · simp [attempt,yes]

private theorem merge_sound {l r : Option Bool} {L R : Prop} {b : Bool}
    (hl : ∀ x, l = some x → (x = true ↔ L))
    (hr : ∀ x, r = some x → (x = true ↔ R))
    (got : merge (l,r) = some b) : b = true ↔ L ∨ R := by
  rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [merge]

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : recognized s = true
  · have choice : merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt_eq_merge,ite_eq_left yes] using hit
    have right (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (s := reduced (Boundary.header s) t s.1) (formula_width _ _) got
    exact (merge_sound (right false) (right true) choice).trans
      (orientations_exact ((recognized_exact s).mp yes)).symm
  · simp [attempt,yes] at hit

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt cap s).orElse fun _ => Component.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (hit : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact) (fun _ => Component.solveMixed_exact) hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solveMixed_exact hit).trans (TwoEdgePaths.image_exact f)

#print axioms aggregate_exact
#print axioms constant_exact
#print axioms verdict_ready
#print axioms tryRow_ready
#print axioms tryRow_exact
#print axioms mem_rowOrder
#print axioms solveResidual_exact
#print axioms attempt_exact
#print axioms solveMixed_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
