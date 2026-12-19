import ResidualCyclicWindowAffineTwoBitContraction

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names mem_local)
open Pair (Axes Word)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16500

abbrev Replies := Option Bool × Option Bool × Option Bool × Option Bool

def replies (cap : Nat) (s : State) (g : Names) (p : Axes) : Replies :=
  let base := localBase s g
  let solve := fun w => Component.solvePieces cap (query base g p w)
  (solve (false,false),solve (false,true),solve (true,false),solve (true,true))

def complete : Replies → Option Table
  | (some a,some b,some c,some d) => some (a,b,c,d)
  | _ => none

def reuse (g : Names) : Option (Nat × Nat) :=
  let x := g.headD 0
  let y := g.tail.headD 0
  if 2 ≤ g.length && x != y then some (x,y) else none

theorem reuse_exact {g : Names} {xy : Nat × Nat} (hit : reuse g = some xy) :
    xy.1 ∈ g ∧ xy.2 ∈ g ∧ xy.1 ≠ xy.2 := by
  rcases g with _ | ⟨x,_ | ⟨y,rest⟩⟩
  · simp [reuse] at hit
  · simp [reuse] at hit
  · by_cases e : x = y
    · simp [reuse,e] at hit
    · simp [reuse,e] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨by simp,by simp,e⟩

def render (s : State) (g : Names) (p : Axes) (t : Table) : Option State :=
  match exteriorPair g p with
  | some xy => some (contractDirect s g p xy t)
  | none => (reuse g).map fun xy => contract s g p xy t

def shrink (s : State) (next : State) : Option State :=
  if next.2.length < s.2.length then some next else none

def finish (s : State) (g : Names) (p : Axes) (t : Table) : Option State :=
  (render s g p t).bind (shrink s)

def atAxes (cap : Nat) (s : State) (g : Names) (p : Axes) : Option State :=
  (complete (replies cap s g p)).bind (finish s g p)

def offer (cap : Nat) (s : State) (g : Names) : Option State :=
  (CutStream.axes s.1 g).bind (atAxes cap s g)

def pick (cap : Nat) (s : State) : Option State :=
  (Marginal.layout s).findSome? (offer cap s)

theorem completed_exact {cap : Nat} {s : State} {g : Names} {p : Axes} {t : Table}
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (width : ∀ r ∈ s.2,r.length ≤ 2) (done : complete (replies cap s g p) = some t) :
    ∀ w,allows t w = true ↔ Feasible s g p w := by
  let base := localBase s g
  let u := fun w => Component.solvePieces cap (query base g p w)
  change complete (u (false,false),u (false,true),u (true,false),u (true,true)) = some t at done
  have phase (w : Word) (b : Bool) (hit : u w = some b) :
      b = true ↔ Feasible s g p w :=
    (Component.solvePieces_exact (q := query base g p w)
      (fun r hr => width r (mem_local.mp hr).1) hit).trans (query_exact s p w inside)
  cases h₀ : u (false,false) <;> cases h₁ : u (false,true) <;>
    cases h₂ : u (true,false) <;> cases h₃ : u (true,true) <;>
    simp [h₀,h₁,h₂,h₃,complete] at done
  cases done
  rintro ⟨x,y⟩
  cases x <;> cases y
  · exact phase _ _ h₀
  · exact phase _ _ h₁
  · exact phase _ _ h₂
  · exact phase _ _ h₃

theorem render_exact {s : State} {g : Names} {p : Axes} {t : Table} {next : State}
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (built : CutStream.axes s.1 g = some p)
    (decided : ∀ w,allows t w = true ↔ Feasible s g p w) (hit : render s g p t = some next) :
    Satisfiable next ↔ Satisfiable s := by
  unfold render at hit
  cases h : exteriorPair g p with
  | some xy =>
    simp only [h,Option.some.injEq] at hit
    subst next
    exact contractDirect_exact built inside h decided
  | none =>
    simp only [h] at hit
    obtain ⟨xy,chosen,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact contract_exact built inside (reuse_exact chosen) decided

private theorem shrink_exact {s next out : State} (hit : shrink s next = some out) :
    out = next ∧ out.2.length < s.2.length := by
  by_cases decrease : next.2.length < s.2.length
  · have eq : next = out := by simpa [shrink,decrease] using hit
    exact eq ▸ ⟨rfl,decrease⟩
  · simp [shrink,decrease] at hit

private theorem offer_hit {cap : Nat} {s : State} {g : Names} {out : State}
    (hit : offer cap s g = some out) :
    ∃ p t, CutStream.axes s.1 g = some p ∧ complete (replies cap s g p) = some t ∧
      render s g p t = some out ∧ out.2.length < s.2.length := by
  obtain ⟨p,built,ran⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,done,rendered⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨next,shown,check⟩ := Option.bind_eq_some_iff.mp rendered
  obtain ⟨rfl,fewer⟩ := shrink_exact check
  exact ⟨p,t,built,done,shown,fewer⟩

theorem pick_exact {cap : Nat} {s out : State} (width : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : pick cap s = some out) : Satisfiable out ↔ Satisfiable s := by
  obtain ⟨g,region,run⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨p,t,built,done,rendered,_⟩ := offer_hit run
  have inside := CutStream.layout_local region
  exact render_exact inside built (completed_exact inside width done) rendered

theorem pick_shape {cap : Nat} {s out : State} (width : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : pick cap s = some out) :
    out.2.length < s.2.length ∧ out.1.length ≤ s.1.length + 4 ∧
      ∀ r ∈ out.2,r.length ≤ 2 := by
  obtain ⟨g,_,run⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨p,t,_,_,rendered,fewer⟩ := offer_hit run
  have board := AffineRows.project_length s.1 g
  have short (m : State) (bounded : m.1.length ≤ 2) (rows : ∀ r ∈ m.2,r.length ≤ 2)
      (extra : Rows) (small : extra.length ≤ 2) :
      (AffineRows.project s.1 g ++ extra ++ m.1).length ≤ s.1.length + 4 ∧
      ∀ r ∈ TwoTerminal.outsideRows s.2 g ++ m.2,r.length ≤ 2 := by
    constructor
    · simp only [List.length_append]
      omega
    · intro r hr
      rcases List.mem_append.mp hr with original | new
      · exact width r (TwoTerminal.mem_outside.mp original).1
      · exact rows r new
  refine ⟨fewer,?_⟩
  unfold render at rendered
  cases h : exteriorPair g p with
  | some xy =>
    simp only [h,Option.some.injEq] at rendered
    subst out
    have facts := menu_size xy (shift (p.1.rhs,p.2.rhs) t)
    simpa [contractDirect] using short _ facts.1 facts.2.2 [] (by decide)
  | none =>
    simp only [h] at rendered
    obtain ⟨xy,_,rfl⟩ := Option.map_eq_some_iff.mp rendered
    have facts := menu_size xy t
    exact short _ facts.1 facts.2.2 (readouts g p xy) (by rfl)

def reduce (cap : Nat) (s : State) : State :=
  let stripped := (LeafContraction.close cap s).1
  (pick cap stripped).getD stripped

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  LeafContraction.solveResidual cap (reduce cap s)

theorem reduce_exact (cap : Nat) (s : State) (width : ∀ r ∈ s.2,r.length ≤ 2) :
    Satisfiable (reduce cap s) ↔ Satisfiable s := by
  unfold reduce
  dsimp only
  cases h : pick cap (LeafContraction.close cap s).1 with
  | none => exact LeafContraction.close_exact cap s width
  | some out =>
    exact (pick_exact (LeafContraction.close_width cap s width) h).trans
      (LeafContraction.close_exact cap s width)

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  have narrowed : ∀ r ∈ (reduce cap s).2,r.length ≤ 2 := by
    unfold reduce
    dsimp only
    have survives := LeafContraction.close_width cap s width
    cases h : pick cap (LeafContraction.close cap s).1 with
    | none => exact survives
    | some out => exact (pick_shape survives h).2.2
  exact (LeafContraction.solveResidual_exact narrowed hit).trans (reduce_exact cap s width)

def branch (cap n : Nat) (phase : Bool) (rows : Rows) : Option Bool :=
  solveResidual cap (Orientation.reduced n phase rows)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if Orientation.recognized s then
    Orientation.merge (branch cap (Boundary.header s) false s.1,
      branch cap (Boundary.header s) true s.1)
  else none

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt cap s).orElse fun _ => LeafContraction.solveMixed cap s

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool := solveMixed cap (TwoEdgePaths.image f)

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : Orientation.recognized s = true
  · have choice : Orientation.merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,yes,ite_true] using hit
    have each (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (Orientation.reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (s := Orientation.reduced (Boundary.header s) t s.1) (formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (out : Orientation.merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [Orientation.merge]
    exact (joined (each false) (each true) choice).trans
      (Orientation.orientations_exact ((Orientation.recognized_exact s).mp yes)).symm
  · simp [attempt,yes] at hit

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (BinaryTorsoPath.Mixed.orElse_sound (fun _ => attempt_exact)
    (fun _ => LeafContraction.solveMixed_exact) hit).trans (TwoEdgePaths.image_exact f)

#print axioms reuse_exact
#print axioms completed_exact
#print axioms render_exact
#print axioms pick_exact
#print axioms pick_shape
#print axioms reduce_exact
#print axioms solveResidual_exact
#print axioms attempt_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.TwoBitContraction
