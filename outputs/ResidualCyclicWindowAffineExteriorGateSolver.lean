import ResidualCyclicWindowAffineExteriorGate

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ExteriorGate

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names mem_outside outsideRows)
open TernaryMixedRelation (Table)
open ThreeBitBranch (Axes Summary axes replace)

set_option maxHeartbeats 2850000
set_option maxRecDepth 17000

def render (g : Names) (p : Axes) (t : Table) : Option State :=
  if t.isEmpty then some ([⟨[],true⟩],[])
  else (ThreeBitBranch.render g p t).orElse fun _ =>
    (LiftedBranch.choose g p).map (LiftedBranch.compiled g p t)

def finish (s : State) (g : Names) (p : Axes) (t : Table) : Option State :=
  (render g p t).bind fun summary =>
    let raw := replace s g summary
    LiftedBranch.accept s (BranchClosure.normalized (BranchClosure.names raw) raw)

def table (rs : Reports) : Table := completion (cells rs true) (cells rs false)

def atAxes (cap : Nat) (s : State) (g : Names) (p : Axes) : Option State :=
  let r := report cap s g p
  if complete r then finish s g p (table r) else none

def offer (cap : Nat) (s : State) (g : Names) : Option State :=
  if (TwoTerminal.localRows s.2 g).isEmpty then none
  else (axes s.1 g).bind (atAxes cap s g)

def pick (cap : Nat) (s : State) : Option State :=
  (Marginal.layout s).findSome? (offer cap s)

attribute [local irreducible] ThreeBitBranch.render LiftedBranch.choose LiftedBranch.compiled in
theorem render_exact {s : State} {g : Names} {p : Axes} {t : Table} {out : State}
    (built : axes s.1 g = some p) (hit : render g p t = some out) :
    Summary s.1 g p t out ∧ ∀ r ∈ out.2,r.length ≤ 2 := by
  by_cases empty : t.isEmpty = true
  · have eq : (([⟨[],true⟩],[]) : State) = out := by simpa [render,empty] using hit
    have none : t = [] := List.isEmpty_iff.mp empty
    subst out t
    refine ⟨⟨?_,?_⟩,by simp⟩
    · intro a b _ _ affine _
      exact False.elim (Bool.false_ne_true (affine _ List.mem_cons_self))
    · intro b _ existsIn
      simp at existsIn
  · cases first : ThreeBitBranch.render g p t with
    | some direct =>
      have eq : direct = out := by simpa [render,empty,first] using hit
      exact eq ▸ ThreeBitBranch.render_data built first
    | none =>
      have second : (LiftedBranch.choose g p).map (LiftedBranch.compiled g p t) = some out := by
        simpa [render,empty,first] using hit
      obtain ⟨k,chosen,rfl⟩ := Option.map_eq_some_iff.mp second
      exact ⟨LiftedBranch.compiled_exact built (LiftedBranch.choose_data chosen),
        LiftedBranch.compiled_width g p t k⟩

attribute [local irreducible] axes report complete cells render replace LiftedBranch.weight in
theorem pick_exact {cap : Nat} {s out : State} (width : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : pick cap s = some out) :
    (Satisfiable out ↔ Satisfiable s) ∧ (∀ r ∈ out.2,r.length ≤ 2) ∧ LiftedBranch.weight out < LiftedBranch.weight s := by
  obtain ⟨g,seen,ran⟩ := List.exists_of_findSome?_eq_some hit
  by_cases empty : (TwoTerminal.localRows s.2 g).isEmpty = true
  · simp [offer,empty] at ran
  · have issued : (axes s.1 g).bind (atAxes cap s g) = some out := by
      simpa only [offer,ite_eq_right empty] using ran
    obtain ⟨p,built,done⟩ := Option.bind_eq_some_iff.mp issued
    by_cases known : complete (report cap s g p) = true
    · let t := table (report cap s g p)
      have compiled : finish s g p t = some out := by simpa only [atAxes,known,ite_true] using done
      obtain ⟨summary,shown,checked⟩ := Option.bind_eq_some_iff.mp compiled
      let raw := replace s g summary
      let next := BranchClosure.normalized (BranchClosure.names raw) raw
      have checked : LiftedBranch.accept s next = some out := checked
      by_cases progress : LiftedBranch.weight next < LiftedBranch.weight s
      · have eq : next = out := by simpa [LiftedBranch.accept,progress] using checked
        subst out
        have inside := CutStream.layout_local seen
        obtain ⟨meaning,short⟩ := render_exact built shown
        have joins := replace_relative built inside (fun _ b e => report_agrees inside width known b e) meaning
        refine ⟨(BranchClosure.normalize_exact (BranchClosure.names_nodup raw) (BranchClosure.names_fit raw).1).trans joins,
          ?_,progress⟩
        intro r hr
        change r ∈ (BranchClosure.normalized (BranchClosure.names raw) raw).2 at hr
        unfold BranchClosure.normalized raw replace at hr
        rcases List.mem_append.mp hr with old | added
        · exact width r (mem_outside.mp old).1
        · exact short r (List.mem_filter.mp added).1
      · simp [LiftedBranch.accept,progress] at checked
    · simp [atAxes,known] at done

def reduce (cap : Nat) (s : State) : State := (pick cap s).getD s

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  LiftedBranch.solveResidual cap (reduce cap s)

attribute [local irreducible] LiftedBranch.solveResidual pick in
theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  cases h : pick cap s with
  | none =>
    have yes : LiftedBranch.solveResidual cap s = some b := by simpa [solveResidual,reduce,h] using hit
    exact LiftedBranch.solveResidual_exact width yes
  | some out =>
    have yes : LiftedBranch.solveResidual cap out = some b := by simpa [solveResidual,reduce,h] using hit
    obtain ⟨same,narrow,_⟩ := pick_exact width h
    exact (LiftedBranch.solveResidual_exact narrow yes).trans same

def branch (cap n : Nat) (phase : Bool) (es : Rows) : Option Bool :=
  solveResidual cap (Orientation.reduced n phase es)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if Orientation.recognized s then
    Orientation.merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
  else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases supported : Orientation.recognized s = true
  · have out : Orientation.merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,supported,ite_true] using hit
    have each (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (Orientation.reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (known : Orientation.merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [Orientation.merge]
    exact (joined (each false) (each true) out).trans
      (Orientation.orientations_exact ((Orientation.recognized_exact s).mp supported)).symm
  · simp [attempt,supported] at hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt cap (TwoEdgePaths.image f)).orElse fun _ => LiftedBranch.tryCNF cap f

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f))
    (fun _ => LiftedBranch.tryCNF_exact) hit

#print axioms render_exact
#print axioms pick_exact
#print axioms solveResidual_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ExteriorGate
