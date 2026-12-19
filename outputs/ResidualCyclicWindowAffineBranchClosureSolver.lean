import ResidualCyclicWindowAffineBranchClosure

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineRows (Board)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names outsideRows mem_outside)

set_option maxHeartbeats 2800000
set_option maxRecDepth 16500

abbrev Stage := State × Bool

def Fits (ns : Names) (s : State) : Prop := Board ns s.1 ∧ s.2.vars ⊆ ns

theorem Fits.uses {ns : Names} {s : State} (h : Fits ns s) : Uses ns s :=
  ⟨fun e he => (h.1 e he).subset,h.2⟩

theorem NewRowsShort.trans {x y z : CNF Nat} (later : NewRowsShort x y)
    (earlier : NewRowsShort y z) : NewRowsShort x z := by
  intro r hr
  exact (later r hr).elim (earlier r) Or.inr

theorem NewRowsShort.width {x y : CNF Nat} (kept : NewRowsShort x y)
    (short : ∀ r ∈ y,r.length ≤ 2) : ∀ r ∈ x,r.length ≤ 2 := by
  intro r hr
  exact (kept r hr).elim (short r) id

def normalized (ns : Names) (s : State) : State := (AffineRows.normalize ns s.1,s.2)

def update (cap : Nat) (ns : Names) (s : State) : Option State :=
  match LeafContraction.pick cap s with
  | some p => some (LeafContraction.contract ns s p.1 p.2)
  | none => (TwoBitContraction.pick cap s).map (normalized ns)

def tick (cap : Nat) (ns : Names) (current : Stage) : Stage :=
  if current.2 then current
  else (update cap ns current.1).elim (current.1,true) (fun next => (next,false))

def start (s : State) : Stage := (normalized (names s) s,false)

def run (cap : Nat) (s : State) : Stage :=
  s.2.foldl (fun p _ => tick cap (names s) p) (start s)

theorem update_shape {cap : Nat} {ns : Names} {s next : State} (valid : Fits ns s)
    (hit : update cap ns s = some next) :
    Fits ns next ∧ next.1.length ≤ s.1.length + 4 ∧
      next.2.length < s.2.length ∧ NewRowsShort next.2 s.2 := by
  unfold update at hit
  cases one : LeafContraction.pick cap s with
  | some packet =>
    simp only [one,Option.some.injEq] at hit
    subst next
    have len := LeafContraction.projectWith_length ns (s.1 ++ packet.2) packet.1
    have added := LeafContraction.pick_width one
    have shape : (LeafContraction.contract ns s packet.1 packet.2).1.length ≤ s.1.length + 4 := by
      simp only [LeafContraction.contract,List.length_append] at len ⊢
      omega
    refine ⟨⟨LeafContraction.projectWith_board ns (s.1 ++ packet.2) packet.1,?_⟩,
      shape,LeafContraction.pick_shortens one,?_⟩
    · intro v hv
      obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp hv
      exact valid.2 (CNF.mem_vars.mpr ⟨r,(mem_outside.mp hr).1,b,hb⟩)
    · exact fun r hr => Or.inl (mem_outside.mp hr).1
  | none =>
    simp only [one] at hit
    obtain ⟨raw,got,rfl⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨kept,count,fewer,body⟩ := twoBit_shape valid.uses got
    exact ⟨⟨AffineRows.normalize_board ns raw.1,kept.2⟩,
      (AffineRows.normalize_length ns raw.1).trans count,fewer,body⟩

theorem update_exact {cap : Nat} {ns : Names} {s next : State}
    (unique : ns.Nodup) (valid : Fits ns s) (width : ∀ r ∈ s.2,r.length ≤ 2)
    (hit : update cap ns s = some next) : Satisfiable next ↔ Satisfiable s := by
  unfold update at hit
  cases one : LeafContraction.pick cap s with
  | some packet =>
    simp only [one,Option.some.injEq] at hit
    subst next
    exact LeafContraction.pick_contract_exact unique valid.uses.1 width one
  | none =>
    simp only [one] at hit
    obtain ⟨raw,got,rfl⟩ := Option.map_eq_some_iff.mp hit
    have retained := (twoBit_shape valid.uses got).1
    exact (normalize_exact unique retained.1).trans (TwoBitContraction.pick_exact width got)

theorem tick_shape {cap : Nat} {ns : Names} {p : Stage} (valid : Fits ns p.1) :
    Fits ns (tick cap ns p).1 ∧ (tick cap ns p).1.1.length ≤ p.1.1.length + 4 ∧
      (tick cap ns p).1.2.length ≤ p.1.2.length ∧ NewRowsShort (tick cap ns p).1.2 p.1.2 ∧
      ((tick cap ns p).2 = false → (tick cap ns p).1.2.length < p.1.2.length) := by
  have keeps : NewRowsShort p.1.2 p.1.2 := fun _ h => Or.inl h
  cases sealed : p.2 with
  | true => simpa [tick,sealed] using And.intro valid keeps
  | false =>
    cases moved : update cap ns p.1 with
    | none => simpa [tick,sealed,moved] using And.intro valid keeps
    | some out =>
      obtain ⟨fit,count,less,short⟩ := update_shape valid moved
      simpa [tick,sealed,moved] using And.intro fit ⟨count,less.le,short,less⟩

theorem tick_exact {cap : Nat} {ns : Names} {p : Stage}
    (distinct : ns.Nodup) (valid : Fits ns p.1) (width : ∀ r ∈ p.1.2,r.length ≤ 2) :
    Satisfiable (tick cap ns p).1 ↔ Satisfiable p.1 := by
  cases sealed : p.2 with
  | true => simp [tick,sealed]
  | false =>
    cases moved : update cap ns p.1 with
    | none => simp [tick,sealed,moved]
    | some out => simpa [tick,sealed,moved] using update_exact distinct valid width moved

theorem start_fits (s : State) : Fits (names s) (start s).1 :=
  ⟨AffineRows.normalize_board (names s) s.1,(names_fit s).2⟩

theorem start_exact (s : State) : Satisfiable (start s).1 ↔ Satisfiable s :=
  normalize_exact (names_nodup s) (names_fit s).1

def History (s : State) (spent : CNF Nat) (current : Stage) : Prop :=
  Fits (names s) current.1 ∧ current.1.1.length ≤ s.1.length + 4 * spent.length ∧
    current.1.2.length ≤ s.2.length ∧ NewRowsShort current.1.2 s.2

theorem history_start (s : State) : History s [] (start s) := by
  refine ⟨start_fits s,?_,le_rfl,fun _ h => Or.inl h⟩
  simpa [start,normalized] using AffineRows.normalize_length (names s) s.1

theorem history_step {cap : Nat} {s : State} {spent : CNF Nat} {current : Stage}
    (past : History s spent current) (r : Clause Nat) :
    History s (spent ++ [r]) (tick cap (names s) current) := by
  obtain ⟨fit,added,kept,short,_⟩ := tick_shape past.1
  have lengthNow := past.2.1
  refine ⟨fit,?_,kept.trans past.2.2.1,short.trans past.2.2.2⟩
  simp only [List.length_append,List.length_singleton]
  omega

private theorem fold_invariant (cap : Nat) (s : State) (todo spent : CNF Nat)
    (p : Stage) (haveIt : History s spent p) :
    History s (spent ++ todo) (todo.foldl (fun st _ => tick cap (names s) st) p) := by
  induction todo generalizing spent p with
  | nil => simpa using haveIt
  | cons r todo ih =>
    simpa only [List.foldl_cons,List.append_assoc,List.singleton_append] using
      ih (spent ++ [r]) (tick cap (names s) p) (history_step haveIt r)

theorem run_invariant (cap : Nat) (s : State) : History s s.2 (run cap s) := by
  simpa only [run,List.nil_append] using fold_invariant cap s s.2 [] (start s) (history_start s)

private theorem fold_exact {cap : Nat} {ns : Names} (distinct : ns.Nodup) (todo : CNF Nat)
    (p : Stage) (valid : Fits ns p.1) (width : ∀ r ∈ p.1.2,r.length ≤ 2) :
    Satisfiable (todo.foldl (fun st _ => tick cap ns st) p).1 ↔ Satisfiable p.1 := by
  induction todo generalizing p with
  | nil => rfl
  | cons r todo ih =>
    have now := tick_shape (cap := cap) valid
    exact (ih _ now.1 (now.2.2.2.1.width width)).trans (tick_exact distinct valid width)

theorem run_exact (cap : Nat) (s : State) (width : ∀ r ∈ s.2,r.length ≤ 2) :
    Satisfiable (run cap s).1 ↔ Satisfiable s :=
  (fold_exact (names_nodup s) s.2 (start s) (start_fits s) width).trans (start_exact s)

theorem run_width (cap : Nat) (s : State) (width : ∀ r ∈ s.2,r.length ≤ 2) :
    ∀ r ∈ (run cap s).1.2,r.length ≤ 2 := (run_invariant cap s).2.2.2.width width

private theorem fold_sealed {cap : Nat} {ns : Names} (fuel : CNF Nat) (p : Stage)
    (sealed : p.2 = true) : fuel.foldl (fun st _ => tick cap ns st) p = p := by
  induction fuel with
  | nil => rfl
  | cons r rest ih => simpa only [List.foldl_cons,tick,sealed,ite_true] using ih

private theorem fold_live {cap : Nat} {ns : Names} (fuel : CNF Nat) (p : Stage)
    (valid : Fits ns p.1) (active : (fuel.foldl (fun st _ => tick cap ns st) p).2 = false) :
    (fuel.foldl (fun st _ => tick cap ns st) p).1.2.length + fuel.length ≤ p.1.2.length := by
  induction fuel generalizing p with
  | nil => simp
  | cons r rest ih =>
    have unsealed : (tick cap ns p).2 = false := by
      cases h : (tick cap ns p).2
      · rfl
      · rw [List.foldl_cons,fold_sealed rest _ h,h] at active
        contradiction
    have shape := tick_shape (cap := cap) valid
    have remaining := ih _ shape.1 (by simpa only [List.foldl_cons] using active)
    have short := shape.2.2.2.2 unsealed
    simp only [List.foldl_cons,List.length_cons]
    omega

private theorem fold_stop {cap : Nat} {ns : Names} (fuel : CNF Nat) (p : Stage)
    (reason : p.2 = true → update cap ns p.1 = none) :
    (fuel.foldl (fun st _ => tick cap ns st) p).2 = true →
      update cap ns (fuel.foldl (fun st _ => tick cap ns st) p).1 = none := by
  induction fuel generalizing p with
  | nil => exact reason
  | cons r rest ih =>
    apply ih
    cases sealed : p.2 with
    | true => simpa [tick,sealed] using reason
    | false =>
      cases h : update cap ns p.1 with
      | none => simp [tick,sealed,h]
      | some out => simp [tick,sealed,h]

theorem run_fixed (cap : Nat) (s : State) : update cap (names s) (run cap s).1 = none := by
  cases sealed : (run cap s).2 with
  | true => exact fold_stop s.2 (start s) (by simp [start]) sealed
  | false =>
    have size := fold_live s.2 (start s) (start_fits s) sealed
    have empty : (run cap s).1.2 = [] := by
      have short : (run cap s).1.2.length + s.2.length ≤ s.2.length := size
      exact List.length_eq_zero_iff.mp (by omega)
    cases got : update cap (names s) (run cap s).1 with
    | none => rfl
    | some out =>
      have no := (update_shape (run_invariant cap s).1 got).2.2.1
      simp [empty] at no

def solveResidual (cap : Nat) (s : State) : Option Bool :=
  let rest := (run cap s).1
  if rest.2.isEmpty then some (XORSAT.solve rest.1)
  else OneBitBranch.solveResidual cap rest

theorem solveResidual_exact {cap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (hit : solveResidual cap s = some b) :
    b = true ↔ Satisfiable s := by
  let rest := (run cap s).1
  change (if rest.2.isEmpty then some (XORSAT.solve rest.1) else OneBitBranch.solveResidual cap rest) =
    some b at hit
  by_cases noRows : rest.2.isEmpty = true
  · have bit : XORSAT.solve rest.1 = b := by simpa only [noRows,ite_true,Option.some.injEq] using hit
    have empty : rest.2 = [] := List.isEmpty_iff.mp noRows
    have same : Satisfiable rest ↔ XORSAT.Satisfiable rest.1 := by
      constructor
      · rintro ⟨a,board,_⟩
        exact ⟨a,board⟩
      · rintro ⟨a,board⟩
        exact ⟨a,board,by simp [empty]⟩
    rw [← bit,XORSAT.solve_eq_true_iff]
    exact same.symm.trans (run_exact cap s width)
  · have got : OneBitBranch.solveResidual cap rest = some b := by
      simpa only [ite_eq_right noRows] using hit
    exact (OneBitBranch.solveResidual_exact (run_width cap s width) got).trans (run_exact cap s width)

def branch (cap n : Nat) (phase : Bool) (rows : Rows) : Option Bool :=
  solveResidual cap (Orientation.reduced n phase rows)

def attempt (cap : Nat) (s : State) : Option Bool :=
  if Orientation.recognized s then
    Orientation.merge (branch cap (Boundary.header s) false s.1,branch cap (Boundary.header s) true s.1)
  else none

theorem attempt_exact {cap : Nat} {s : State} {b : Bool} (hit : attempt cap s = some b) :
    b = true ↔ Satisfiable s := by
  by_cases yes : Orientation.recognized s = true
  · have choice : Orientation.merge (branch cap (Boundary.header s) false s.1,
        branch cap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,yes,ite_true] using hit
    have each (t x : Bool) (got : branch cap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (Orientation.reduced (Boundary.header s) t s.1) :=
      solveResidual_exact (formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (out : Orientation.merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [Orientation.merge]
    exact (joined (each false) (each true) choice).trans
      (Orientation.orientations_exact ((Orientation.recognized_exact s).mp yes)).symm
  · simp [attempt,yes] at hit

def tryCNF (cap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt cap (TwoEdgePaths.image f)).orElse fun _ => TwoBitContraction.tryCNF cap f

theorem tryCNF_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : tryCNF cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f))
    (fun _ => TwoBitContraction.tryCNF_exact) hit

#print axioms update_shape
#print axioms update_exact
#print axioms tick_shape
#print axioms tick_exact
#print axioms run_invariant
#print axioms run_exact
#print axioms run_fixed
#print axioms solveResidual_exact
#print axioms tryCNF_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.BranchClosure
