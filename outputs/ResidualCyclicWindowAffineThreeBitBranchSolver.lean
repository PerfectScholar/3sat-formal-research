import ResidualCyclicWindowAffineThreeBitBranch
import ResidualCyclicWindowRelativeBinarySeparatorRankTripleBatch

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ThreeBitBranch

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRows (Eqn)
open AffineRelativeBasis (holds_append)
open TwoTerminal (Names mem_local)
open TernaryMixedRelation (Point Table points pointOf)
open TwoBitContraction (rim readout shrink localBase)

set_option maxHeartbeats 3100000
set_option maxRecDepth 17000

def outsidePorts (g : Names) (p : Axes) : Option Ports :=
  let x := rim g p.1
  let y := rim g p.2.1
  let z := rim g p.2.2
  if x.length = 1 && y.length = 1 && z.length = 1 then some (x.headD 0,y.headD 0,z.headD 0) else none

def reusePorts (g : Names) : Option Ports :=
  let x := g.headD 0
  let y := g.tail.headD 0
  let z := g.tail.tail.headD 0
  if 3 ≤ g.length && x != y && x != z && y != z then some (x,y,z) else none

def flip (rhs : Point) (w : Point) : Point := (w.1 + rhs.1,w.2.1 + rhs.2.1,w.2.2 + rhs.2.2)

def signs (p : Axes) : Point := (p.1.rhs,p.2.1.rhs,p.2.2.rhs)

def translate (p : Axes) (t : Table) : Table :=
  points.filter fun w => t.contains (flip (signs p) w)

def readouts (g : Names) (p : Axes) (v : Ports) : Rows :=
  [readout g p.1 v.1,readout g p.2.1 v.2.1,readout g p.2.2 v.2.2]

def aliasSummary (g : Names) (p : Axes) (v : Ports) (summary : State) : State :=
  (readouts g p v ++ summary.1,summary.2)

theorem exterior_data {g : Names} {p : Axes} {v : Ports} (got : outsidePorts g p = some v) :
    rim g p.1 = [v.1] ∧ rim g p.2.1 = [v.2.1] ∧ rim g p.2.2 = [v.2.2] := by
  unfold outsidePorts at got
  dsimp only at got
  split at got
  · rename_i ready
    have all : (rim g p.1).length = 1 ∧ (rim g p.2.1).length = 1 ∧ (rim g p.2.2).length = 1 := by
      simpa only [Bool.and_eq_true,decide_eq_true_eq,and_assoc] using ready
    cases got
    exact ⟨List.length_eq_one_iff.mp all.1 |>.elim (fun _ h => by rw [h]; rfl),
      List.length_eq_one_iff.mp all.2.1 |>.elim (fun _ h => by rw [h]; rfl),
      List.length_eq_one_iff.mp all.2.2 |>.elim (fun _ h => by rw [h]; rfl)⟩
  · contradiction

theorem reuse_data {g : Names} {v : Ports} (got : reusePorts g = some v) :
    v.1 ∈ g ∧ v.2.1 ∈ g ∧ v.2.2 ∈ g ∧ v.1 ≠ v.2.1 ∧ v.1 ≠ v.2.2 ∧ v.2.1 ≠ v.2.2 := by
  rcases g with _ | ⟨x,_ | ⟨y,_ | ⟨z,tail⟩⟩⟩
  · simp [reusePorts] at got
  · simp [reusePorts] at got
  · simp [reusePorts] at got
  · unfold reusePorts at got
    dsimp only at got
    split at got
    · rename_i ok
      cases got
      simpa [and_assoc] using ok
    · contradiction

theorem readouts_exact {es : Rows} {g : Names} {p : Axes} {a b : Nat → Bool}
    (found : axes es g = some p) (valid : es.Holds b) (agree : Cofactor.AgreesOutside g b a) (v : Ports) :
    (readouts g p v).Holds a ↔ pointOf v a = signature g p b := by
  have haveRows := source_rows found valid
  have x := haveRows p.1 (by simp [rows])
  have y := haveRows p.2.1 (by simp [rows])
  have z := haveRows p.2.2 (by simp [rows])
  simp [readouts,AffineSystem.Holds,pointOf,signature,TwoBitContraction.readout_exact x agree v.1,
    TwoBitContraction.readout_exact y agree v.2.1,TwoBitContraction.readout_exact z agree v.2.2]

theorem outside_signature {es : Rows} {g : Names} {p : Axes} {v : Ports}
    {a b : Nat → Bool} (found : axes es g = some p) (chosen : outsidePorts g p = some v)
    (valid : es.Holds b) (agree : Cofactor.AgreesOutside g b a) :
    flip (signs p) (pointOf v a) = signature g p b := by
  obtain ⟨hx,hy,hz⟩ := exterior_data chosen
  have held := source_rows found valid
  have atPort (e : Eqn) (w : Nat) (hr : rim g e = [w]) (good : e.Holds b) :
      a w + e.rhs = parity (mask e g) b := by
    have off : w ∉ g := by
      have inRim : w ∈ rim g e := by rw [hr]; simp
      simpa using (List.mem_filter.mp inRim).2
    have law := good
    change parity e.vars b = e.rhs at law
    have expand : parity e.vars b = parity (mask e g) b + b w := by
      have stays : CutStream.splice g b b = b := by funext i; simp [CutStream.splice]
      conv_lhs => rw [← stays,splice_parity]
      change parity (mask e g) b + parity (rim g e) b = _
      simp [hr,parity]
    rw [expand,agree w off] at law
    rw [← law]
    cases a w <;> cases parity (mask e g) b <;> rfl
  exact Prod.ext (atPort p.1 v.1 hx (held _ (by simp [rows])))
    (Prod.ext (atPort p.2.1 v.2.1 hy (held _ (by simp [rows])))
      (atPort p.2.2 v.2.2 hz (held _ (by simp [rows]))))

theorem translate_exact (p : Axes) (t : Table) (w : Point) :
    (translate p t).contains w = true ↔ t.contains (flip (signs p) w) = true := by
  simp [translate,TernaryMixedRelation.points_complete]

attribute [local irreducible] axes Encoding.compile outsidePorts translate in
theorem direct_summary {es : Rows} {g : Names} {p : Axes} {v : Ports} {t : Table} {out : State}
    (built : axes es g = some p) (fits : outsidePorts g p = some v)
    (compiled : Encoding.compile v (translate p t) = some out) :
    Summary es g p t out := by
  constructor
  · intro a b valid agree eqs cls
    have got := (Encoding.compile_exact compiled a).mp ⟨eqs,cls⟩
    have permitted := (translate_exact p t _).mp got
    rwa [outside_signature built fits valid agree] at permitted
  · intro b valid certified
    have correct := outside_signature built fits valid (a := b) (fun _ _ => rfl)
    have got : (translate p t).contains (pointOf v b) = true :=
      (translate_exact p t _).mpr (correct.symm ▸ certified)
    have ready := (Encoding.compile_exact compiled b).mpr got
    exact ⟨b,fun _ _ => rfl,ready⟩

attribute [local irreducible] axes Encoding.compile reusePorts readouts in
theorem alias_summary {es : Rows} {g : Names} {p : Axes} {v : Ports} {t : Table} {out : State}
    (built : axes es g = some p) (fits : reusePorts g = some v)
    (compiled : Encoding.compile v t = some out) :
    Summary es g p t (aliasSummary g p v out) := by
  constructor
  · intro a b valid agree eqs cls
    obtain ⟨wires,data⟩ := (holds_append ..).mp eqs
    have word := (readouts_exact built valid agree v).mp wires
    have got := (Encoding.compile_exact compiled a).mp ⟨data,cls⟩
    rwa [word] at got
  · intro b valid certified
    obtain ⟨inside₁,inside₂,inside₃,apart₁,apart₂,apart₃⟩ := reuse_data fits
    let w := signature g p b
    let a := fun i => if i = v.1 then w.1 else if i = v.2.1 then w.2.1 else if i = v.2.2 then w.2.2 else b i
    have agree : Cofactor.AgreesOutside g b a := by
      intro i away
      have h₁ : i ≠ v.1 := fun h => away (h.symm ▸ inside₁)
      have h₂ : i ≠ v.2.1 := fun h => away (h.symm ▸ inside₂)
      have h₃ : i ≠ v.2.2 := fun h => away (h.symm ▸ inside₃)
      simp [a,h₁,h₂,h₃]
    have same : pointOf v a = w := by
      simp [pointOf,a,Ne.symm apart₁,Ne.symm apart₂,Ne.symm apart₃]
    have wires := (readouts_exact built valid agree v).mpr same
    have ready := (Encoding.compile_exact compiled a).mpr (same.symm ▸ certified)
    exact ⟨a,agree,(holds_append ..).mpr ⟨wires,ready.1⟩,ready.2⟩

abbrev Reports := List (Point × Option Bool)

def replies (cap : Nat) (s : State) (g : Names) (p : Axes) : Reports :=
  let base := localBase s g
  points.map fun w => (w,Component.solvePieces cap (query base g p w))

attribute [local irreducible] Component.solvePieces query localBase TernaryMixedRelation.points in
theorem replies_exact {cap : Nat} {s : State} {g : Names} {p : Axes}
    (inside : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g) (width : ∀ r ∈ s.2,r.length ≤ 2)
    (full : Encoding.complete (replies cap s g p) = true) (w : Point) :
    (Encoding.admitted (replies cap s g p)).contains w = true ↔ Feasible s g p w := by
  let solve := fun w => Component.solvePieces cap (query (localBase s g) g p w)
  have listed : (w,solve w) ∈ replies cap s g p := List.mem_map_of_mem (TernaryMixedRelation.points_complete w)
  obtain ⟨b,got⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp full _ listed)
  change solve w = some b at got
  have admitted : (Encoding.admitted (replies cap s g p)).contains w = true ↔ solve w = some true :=
    SeparatorRank.TripleBatch.cells_lookup solve w true
  rw [admitted,got,Option.some.injEq]
  have small (r : Clause Nat) (hr : r ∈ (query (localBase s g) g p w).2) : r.length ≤ 2 := by
    unfold query localBase at hr
    exact width r (mem_local.mp hr).1
  exact (Component.solvePieces_exact (q := query (localBase s g) g p w) small got).trans
    (query_exact s p w inside)

def render (g : Names) (p : Axes) (t : Table) : Option State :=
  match outsidePorts g p with
  | some v => Encoding.compile v (translate p t)
  | none => (reusePorts g).bind fun v => (Encoding.compile v t).map (aliasSummary g p v)

def finish (s : State) (g : Names) (p : Axes) (t : Table) : Option State :=
  (render g p t).bind fun summary => shrink s (replace s g summary)

def atAxes (cap : Nat) (s : State) (g : Names) (p : Axes) : Option State :=
  let r := replies cap s g p
  if Encoding.complete r then finish s g p (Encoding.admitted r) else none

def offer (cap : Nat) (s : State) (g : Names) : Option State :=
  if (TwoTerminal.localRows s.2 g).isEmpty then none
  else (axes s.1 g).bind (atAxes cap s g)

def pick (cap : Nat) (s : State) : Option State :=
  (Marginal.layout s).findSome? (offer cap s)

attribute [local irreducible] Encoding.compile outsidePorts reusePorts translate in
theorem render_data {es : Rows} {g : Names} {p : Axes} {t : Table} {out : State}
    (built : axes es g = some p) (hit : render g p t = some out) :
    Summary es g p t out ∧ (∀ r ∈ out.2,r.length ≤ 2) := by
  unfold render at hit
  cases h : outsidePorts g p with
  | some v =>
    have found : Encoding.compile v (translate p t) = some out := by simpa only [h] using hit
    exact ⟨direct_summary built h found,fun r hr => (Encoding.compile_shape found).2.2 r hr |>.1⟩
  | none =>
    simp only [h] at hit
    obtain ⟨v,reused,issued⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨q,compiled,rfl⟩ := Option.map_eq_some_iff.mp issued
    exact ⟨alias_summary built reused compiled,fun r hr => (Encoding.compile_shape compiled).2.2 r hr |>.1⟩

attribute [local irreducible] axes replies Encoding.complete Encoding.admitted render replace in
theorem pick_exact {cap : Nat} {s out : State} (width : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : pick cap s = some out) :
    (Satisfiable out ↔ Satisfiable s) ∧ (∀ r ∈ out.2,r.length ≤ 2) ∧ out.2.length < s.2.length := by
  obtain ⟨g,seen,ran⟩ := List.exists_of_findSome?_eq_some hit
  have active : (TwoTerminal.localRows s.2 g).isEmpty ≠ true := by
    intro no
    simp [offer,no] at ran
  have trial : (axes s.1 g).bind (atAxes cap s g) = some out := by
    simpa only [offer,ite_eq_right active] using ran
  obtain ⟨p,built,replied⟩ := Option.bind_eq_some_iff.mp trial
  by_cases known : Encoding.complete (replies cap s g p) = true
  · have released : finish s g p (Encoding.admitted (replies cap s g p)) = some out := by
      simpa only [atAxes,known,ite_true] using replied
    obtain ⟨summary,rendered,shrunk⟩ := Option.bind_eq_some_iff.mp released
    by_cases decrease : (replace s g summary).2.length < s.2.length
    · have eq : replace s g summary = out := by simpa [shrink,decrease] using shrunk
      subst out
      obtain ⟨okay,short⟩ := render_data built rendered
      have inside := CutStream.layout_local seen
      refine ⟨replace_exact built inside (replies_exact inside width known) okay,?_,decrease⟩
      intro r hr
      unfold replace at hr
      rcases List.mem_append.mp hr with old | copied
      · exact width r (TwoTerminal.mem_outside.mp old).1
      · exact short r (List.mem_filter.mp copied).1
    · simp [shrink,decrease] at shrunk
  · simp [atAxes,known] at replied

def reduce (cap : Nat) (s : State) : State :=
  let stable := (BranchClosure.run cap s).1
  (pick cap stable).getD stable

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  BranchClosure.solveResidual cap (reduce cap s)

attribute [local irreducible] BranchClosure.run BranchClosure.solveResidual pick in
theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  have stableWidth := BranchClosure.run_width cap s width
  cases h : pick cap (BranchClosure.run cap s).1 with
  | none =>
    have yes : BranchClosure.solveResidual cap (BranchClosure.run cap s).1 = some b := by
      simpa [solveResidual,reduce,h] using hit
    exact (BranchClosure.solveResidual_exact stableWidth yes).trans (BranchClosure.run_exact cap s width)
  | some out =>
    have yes : BranchClosure.solveResidual cap out = some b := by simpa [solveResidual,reduce,h] using hit
    have now := pick_exact stableWidth h
    exact ((BranchClosure.solveResidual_exact now.2.1 yes).trans now.1).trans (BranchClosure.run_exact cap s width)

def branch (cap n : Nat) (phase : Bool) (rs : Rows) : Option Bool :=
  solveResidual cap (Orientation.reduced n phase rs)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if Orientation.recognized s then
    Orientation.merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
  else none

attribute [local irreducible] Orientation.recognized in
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
  (attempt cap (TwoEdgePaths.image f)).orElse fun _ => BranchClosure.tryCNF cap f

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f))
    (fun _ => BranchClosure.tryCNF_exact) hit

#print axioms direct_summary
#print axioms alias_summary
#print axioms replies_exact
#print axioms pick_exact
#print axioms solveResidual_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.ThreeBitBranch
