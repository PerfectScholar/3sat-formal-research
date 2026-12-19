import ResidualAffineBlockRepairNative

/-! Check the cover of a clause block by two affine directions on pinned orbit representatives. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin
open AffineRows (Eqn Equations)
open AffineClauseVolume (Satisfiable deny deny_exact)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods (linear_add)

abbrev Move := Support × Support
abbrev Bits := Bool × Bool
abbrev Pivots := Nat × Nat

def signature (p : Move) (v : Nat) : Bits := (p.1.contains v,p.2.contains v)

def nonzero (b : Bits) : Bool := b.1 || b.2

def independent (x y : Bits) : Bool := nonzero x && nonzero y && (x != y)

def second (p : Move) (names : List Nat) (v : Nat) : Option Pivots :=
  (names.find? (fun w => independent (signature p v) (signature p w))).map (fun w => (v,w))

def pivot (p : Move) (names : List Nat) : Option Pivots :=
  (names.find? (fun v => nonzero (signature p v))).bind (second p names)

def column (bits : Bits) (s : Bits) : Bool := (bits.1 && s.1) + (bits.2 && s.2)

def move (p : Move) (bits : Bits) (a : Nat → Bool) (v : Nat) : Bool :=
  column bits (signature p v) + a v

def toggle (p : Move) (r : Clause Nat) : Bool := BlockRepair.touched p.1 r || BlockRepair.touched p.2 r

def inside (p : Move) (f : CNF Nat) : CNF Nat := f.filter (toggle p)

def outside (p : Move) (f : CNF Nat) : CNF Nat := f.filter fun r => !(toggle p r)

def anchor (pw : Pivots) (g : Equations) : Equations := ⟨[pw.1],false⟩ :: ⟨[pw.2],false⟩ :: g

def turnEquation (ns : Support) (e : Eqn) : Eqn :=
  ⟨e.vars,e.rhs + (e.vars.map ns.contains).sum⟩

def turnSystem (ns : Support) (g : Equations) : Equations := g.map (turnEquation ns)

def pairsFor (rows : List Denials) (p : Denials) : List Equations :=
  rows.map fun q => p.1 ++ q.2

def failures (ns : Support) (f : CNF Nat) : List Equations :=
  let rows := f.map (BlockRepair.entry ns)
  rows.flatMap (pairsFor rows)

def feasible (g : Equations) (rows : List Equations) : List Equations :=
  rows.filter fun d => XORSAT.solve (g ++ d)

def crosses (g : Equations) (l r : List Equations) : Bool :=
  l.all fun a => r.all fun b => !XORSAT.solve (g ++ a ++ b)

def noCross (g : Equations) (ns : Support) (rows : List Equations) : Bool :=
  crosses g (feasible g rows) (feasible g (rows.map (turnSystem ns)))

def covers (g : Equations) (p : Move) (f : CNF Nat) : Bool :=
  noCross g p.2 (failures p.1 f)

def confirmed (g : Equations) (f : CNF Nat) (p : Move) (vw : Pivots) : Bool :=
  let region := inside p f
  (!region.isEmpty && BlockRepair.homogeneous g p.1 && BlockRepair.homogeneous g p.2) &&
    covers (anchor vw g) p region

def ready (g : Equations) (f : CNF Nat) (p : Move) : Bool :=
  (pivot p f.distinctVars).elim false (confirmed g f p)

private theorem noZero_or_different {s t : Bits} (first : nonzero s = true) :
    independent s t = true ↔ nonzero t = true ∧ t ≠ s := by
  simp [independent,first,ne_comm]

theorem pivot_exact {p : Move} {names : List Nat} {vw : Pivots} (hit : pivot p names = some vw) :
    vw.1 ∈ names ∧ vw.2 ∈ names ∧ independent (signature p vw.1) (signature p vw.2) = true := by
  unfold pivot at hit
  obtain ⟨v,one,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨w,two,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨List.mem_of_find?_eq_some one,List.mem_of_find?_eq_some two,
    List.find?_some (p := fun w => independent (signature p v) (signature p w)) two⟩

theorem pivot_complete (p : Move) (names : List Nat) :
    (pivot p names).isSome = true ↔
      ∃ v ∈ names, ∃ w ∈ names, independent (signature p v) (signature p w) = true := by
  constructor
  · intro yes
    obtain ⟨vw,hit⟩ := Option.isSome_iff_exists.mp yes
    have facts := pivot_exact hit
    exact ⟨vw.1,facts.1,vw.2,facts.2.1,facts.2.2⟩
  · rintro ⟨v,hv,w,hw,different⟩
    have sx := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp different).1).1
    have sy := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp different).1).2
    cases hit : names.find? (fun a => nonzero (signature p a)) with
    | none => exact (List.find?_eq_none.mp hit v hv sx).elim
    | some a =>
      have sa := List.find?_some hit
      have choice : ∃ b ∈ names, independent (signature p a) (signature p b) = true := by
        by_cases equal : signature p v = signature p a
        · exact ⟨w,hw,by simpa only [equal] using different⟩
        · exact ⟨v,hv,(noZero_or_different sa).mpr ⟨sx,equal⟩⟩
      obtain ⟨b,hb,ok⟩ := choice
      cases found : names.find? (fun z => independent (signature p a) (signature p z)) with
      | none => exact (List.find?_eq_none.mp found b hb ok).elim
      | some _ => simp [pivot,second,hit,found]

private theorem coladd (a b s : Bits) :
    column (a.1 + b.1,a.2 + b.2) s = column a s + column b s := by
  rcases a with ⟨a,d⟩
  rcases b with ⟨b,e⟩
  rcases s with ⟨x,y⟩
  cases a <;> cases d <;> cases b <;> cases e <;> cases x <;> cases y <;> decide

theorem move_compose (p : Move) (b c : Bits) (a : Nat → Bool) :
    move p b (move p c a) = move p (b.1+c.1,b.2+c.2) a := by
  funext v
  simp only [move,coladd,add_assoc]

private theorem no_flip (a : Bool) : false + a = a := by cases a <;> decide

theorem move_forms (p : Move) (a : Nat → Bool) :
    move p (false,false) a = a ∧ move p (true,false) a = shift p.1 a ∧
      move p (false,true) a = shift p.2 a ∧ move p (true,true) a = shift p.1 (shift p.2 a) := by
  have c0 (x y : Bool) : column (false,false) (x,y) = false := by cases x <;> cases y <;> decide
  have c1 (x y : Bool) : column (true,false) (x,y) = x := by cases x <;> cases y <;> decide
  have c2 (x y : Bool) : column (false,true) (x,y) = y := by cases x <;> cases y <;> decide
  have c3 (x y : Bool) : column (true,true) (x,y) = x+y := by cases x <;> cases y <;> decide
  refine ⟨?_,?_,?_,?_⟩ <;> funext v <;>
    simp only [move,signature,shift,c0,c1,c2,c3,no_flip,add_assoc]

theorem homogeneous_move {g : Equations} {p : Move} {a : Nat → Bool}
    (base : g.Holds a) (h1 : homogeneous g p.1 = true) (h2 : homogeneous g p.2 = true)
    (b : Bits) : g.Holds (move p b a) := by
  have ⟨zero,one,two,both⟩ := move_forms p a
  rcases b with ⟨x,y⟩
  cases x <;> cases y
  · rw [zero]; exact base
  · rw [two]; exact shift_model base h2
  · rw [one]; exact shift_model base h1
  · rw [both]; exact shift_model (shift_model base h2) h1

private theorem choose_bits (x y : Bits) (hx : independent x y = true) (u v : Bool) :
    ∃ b : Bits, column b x + u = false ∧ column b y + v = false := by
  refine ⟨((y.2 && u) + (x.2 && v),(y.1 && u) + (x.1 && v)),?_⟩
  rcases x with ⟨x₁,x₂⟩
  rcases y with ⟨y₁,y₂⟩
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> cases u <;> cases v <;>
    revert hx <;> decide

private theorem anchor_exact (vw : Pivots) (g : Equations) (a : Nat → Bool) :
    (anchor vw g).Holds a ↔ a vw.1 = false ∧ a vw.2 = false ∧ g.Holds a := by
  simp [anchor,AffineSystem.Holds,AffineEquation.Holds,← Bool.zero_eq_false]

theorem pinned_suffices {g : Equations} {p : Move} {vw : Pivots} {f : CNF Nat}
    (ok : independent (signature p vw.1) (signature p vw.2) = true)
    (h1 : homogeneous g p.1 = true) (h2 : homogeneous g p.2 = true) :
    (∀ a, (anchor vw g).Holds a → ∃ b, f.eval (move p b a) = true) ↔
      (∀ a, g.Holds a → ∃ b, f.eval (move p b a) = true) := by
  constructor
  · intro checked a base
    obtain ⟨b,zero1,zero2⟩ := choose_bits (signature p vw.1) (signature p vw.2) ok (a vw.1) (a vw.2)
    obtain ⟨c,found⟩ := checked (move p b a) ((anchor_exact ..).mpr
      ⟨zero1,zero2,homogeneous_move base h1 h2 b⟩)
    rw [move_compose] at found
    exact ⟨_,found⟩
  · intro all a anchored
    exact all a ((anchor_exact ..).mp anchored).2.2

theorem outside_invariant (p : Move) (f : CNF Nat) (a : Nat → Bool) (b : Bits) :
    (outside p f).eval (move p b a) = (outside p f).eval a := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨r,hr,s,hl⟩ := CNF.mem_vars.mp hv
  have no : toggle p r = false := by simpa only [Bool.not_eq_true'] using (List.mem_filter.mp hr).2
  have clear (ns : Support) (h : touched ns r = false) : ns.contains v = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have yes : touched ns r = true := List.any_eq_true.mpr ⟨(v,s),hl,hit⟩
    rw [h] at yes
    contradiction
  have ⟨left,right⟩ := Bool.or_eq_false_iff.mp no
  simp only [move,column,signature,clear p.1 left,clear p.2 right,Bool.and_false,no_flip]

private theorem turn_system_exact (ns : Support) (g : Equations) (a : Nat → Bool) :
    (turnSystem ns g).Holds a ↔ g.Holds (shift ns a) := by
  have equation (e : Eqn) : (turnEquation ns e).Holds a ↔ e.Holds (shift ns a) := by
    change GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear e.vars a =
      e.rhs + GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear e.vars ns.contains ↔
      GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear e.vars (fun v => ns.contains v+a v) = e.rhs
    rw [linear_add]
    generalize (GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear e.vars a) = x
    generalize (GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.linear e.vars ns.contains) = y
    cases x <;> cases y <;> cases e.rhs <;> decide
  simp only [turnSystem,AffineSystem.Holds,List.forall_mem_map,equation]

private theorem append_exact (f g : Equations) (a : Nat → Bool) :
    (f ++ g).Holds a ↔ f.Holds a ∧ g.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

private theorem denial_present (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = false ↔ ∃ r ∈ f, r.eval a = false := by
  rw [Bool.eq_false_iff,ne_eq,CNF.eval_eq_true_iff]
  push Not
  simp only [← Bool.eq_false_iff]

theorem failures_exact (ns : Support) (f : CNF Nat) (a : Nat → Bool) :
    (∃ rows ∈ failures ns f, (rows : Equations).Holds a) ↔
      f.eval a = false ∧ f.eval (shift ns a) = false := by
  simp only [failures,pairsFor,List.mem_flatMap,List.mem_map,BlockRepair.entry]
  constructor
  · rintro ⟨d,⟨_,⟨r,hr,rfl⟩,_,⟨s,hs,rfl⟩,rfl⟩,valid⟩
    have ⟨no,turned⟩ := (append_exact ..).mp valid
    refine ⟨(denial_present ..).mpr ⟨r,hr,(deny_exact ..).mp no⟩,
      (denial_present ..).mpr ⟨s,hs,?_⟩⟩
    simpa [turn_row_exact] using (deny_exact ..).mp turned
  · rintro ⟨aBad,bBad⟩
    obtain ⟨r,hr,no⟩ := (denial_present ..).mp aBad
    obtain ⟨s,hs,turned⟩ := (denial_present ..).mp bBad
    refine ⟨deny r ++ deny (turnRow ns s),
      ⟨_,⟨r,hr,rfl⟩,_,⟨s,hs,rfl⟩,rfl⟩,(append_exact ..).mpr ⟨(deny_exact ..).mpr no,?_⟩⟩
    exact (deny_exact ..).mpr (by simpa only [turn_row_exact] using turned)

theorem no_cross_exact (g : Equations) (ns : Support) (rows : List Equations) :
    noCross g ns rows = true ↔
      ∀ a, g.Holds a → ¬ ((∃ l ∈ rows, (l : Equations).Holds a) ∧
        (∃ r ∈ rows, (r : Equations).Holds (shift ns a))) := by
  have atPair (a b : Equations) :
      (!XORSAT.solve (g ++ a ++ b)) = true ↔ ¬ ∃ z, g.Holds z ∧ a.Holds z ∧ b.Holds z := by
    simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,
      append_exact,and_assoc]
  simp only [noCross,crosses,List.all_eq_true,atPair]
  constructor
  · rintro check a base ⟨⟨l,hl,land⟩,r,hr,rand⟩
    have first : l ∈ feasible g rows := List.mem_filter.mpr
      ⟨hl,(XORSAT.solve_eq_true_iff _).mpr ⟨a,(append_exact ..).mpr ⟨base,land⟩⟩⟩
    have shifted := (turn_system_exact ns r a).mpr rand
    have second : turnSystem ns r ∈ feasible g (rows.map (turnSystem ns)) := List.mem_filter.mpr
      ⟨List.mem_map_of_mem hr,(XORSAT.solve_eq_true_iff _).mpr ⟨a,(append_exact ..).mpr ⟨base,shifted⟩⟩⟩
    exact check l first _ second ⟨a,base,land,shifted⟩
  · rintro check l lh r rh ⟨a,base,known,shifted⟩
    have listed := (List.mem_filter.mp lh).1
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_filter.mp rh).1
    exact check a base ⟨⟨l,listed,known⟩,t,ht,(turn_system_exact ..).mp shifted⟩

theorem covers_exact (g : Equations) (p : Move) (f : CNF Nat) :
    covers g p f = true ↔ ∀ a, g.Holds a → ∃ b : Bits, f.eval (move p b a) = true := by
  simp only [covers,no_cross_exact,failures_exact]
  constructor
  · intro check a base
    have ⟨zero,one,two,both⟩ := move_forms p a
    have ok := check a base
    by_contra no
    have invalid (b : Bits) := Bool.eq_false_iff.mpr (fun yes => no ⟨b,yes⟩)
    exact ok ⟨⟨by simpa only [zero] using invalid (false,false),
      by simpa only [one] using invalid (true,false)⟩,
      by simpa only [two] using invalid (false,true),
      by simpa only [both] using invalid (true,true)⟩
  · rintro all a base ⟨⟨b00,b10⟩,b01,b11⟩
    have ⟨zero,one,two,both⟩ := move_forms p a
    obtain ⟨⟨b,c⟩,fit⟩ := all a base
    cases b <;> cases c
    · exact Bool.noConfusion (b00.symm.trans (zero ▸ fit))
    · exact Bool.noConfusion (b01.symm.trans (two ▸ fit))
    · exact Bool.noConfusion (b10.symm.trans (one ▸ fit))
    · exact Bool.noConfusion (b11.symm.trans (both ▸ fit))

private theorem ready_parts {g : Equations} {f : CNF Nat} {p : Move} (ok : ready g f p = true) :
    ∃ vw, pivot p f.distinctVars = some vw ∧ !(inside p f).isEmpty = true ∧
      homogeneous g p.1 = true ∧ homogeneous g p.2 = true ∧
      covers (anchor vw g) p (inside p f) = true := by
  cases hit : pivot p f.distinctVars with
  | none => simp [ready,hit] at ok
  | some vw =>
    simp only [ready,hit,Option.elim_some,confirmed,Bool.and_eq_true] at ok
    exact ⟨vw,rfl,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

theorem remove_exact {g : Equations} {f : CNF Nat} {p : Move} (ok : ready g f p = true) :
    Satisfiable (g,outside p f) ↔ Satisfiable (g,f) := by
  obtain ⟨vw,hit,_,h1,h2,cover⟩ := ready_parts ok
  have uniform := (pinned_suffices (g := g) (f := inside p f) (pivot_exact hit).2.2 h1 h2).mp
    ((covers_exact ..).mp cover)
  constructor
  · rintro ⟨a,base,rest⟩
    obtain ⟨b,fit⟩ := uniform a base
    refine ⟨move p b a,homogeneous_move base h1 h2 b,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases h : toggle p r
    · have prior := (outside_invariant p f a b).trans rest
      exact (CNF.eval_eq_true_iff ..).mp prior r (List.mem_filter.mpr ⟨used,by simp [h]⟩)
    · exact (CNF.eval_eq_true_iff ..).mp fit r (List.mem_filter.mpr ⟨used,h⟩)
  · rintro ⟨a,base,fit⟩
    exact ⟨a,base,(CNF.eval_eq_true_iff ..).mpr fun r seen =>
      (CNF.eval_eq_true_iff ..).mp fit r (List.mem_filter.mp seen).1⟩

theorem failures_count (ns : Support) (f : CNF Nat) : (failures ns f).length = f.length ^ 2 := by
  simp [failures,pairsFor,List.length_flatMap,Function.comp_def,List.map_const',List.sum_replicate,pow_two]

def probe (g : Equations) (f : CNF Nat) (bank : List Support) (ns : Support) : Option Move :=
  (bank.find? (fun ms => ready g f (ns,ms))).map fun ms => (ns,ms)

def select (g : Equations) (f : CNF Nat) : Option Move :=
  let bank := BlockRepair.candidates f
  bank.findSome? (probe g f bank)

def eraseUsing (g : Equations) (f : CNF Nat) (p : Move) : CNF Nat :=
  Peel.close (g,outside p f)

def step (g : Equations) (f : CNF Nat) : CNF Nat :=
  (select g f).elim f (eraseUsing g f)

def close (s : State) : CNF Nat := (step s.1)^[s.2.length] s.2

theorem select_ready {g : Equations} {f : CNF Nat} {p : Move} (hit : select g f = some p) :
    ready g f p = true := by
  obtain ⟨ns,_,found⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨ms,chosen,rfl⟩ := Option.map_eq_some_iff.mp found
  exact List.find?_some (p := fun ms => ready g f (ns,ms)) chosen

theorem step_sat (g : Equations) (f : CNF Nat) : Satisfiable (g,step g f) ↔ Satisfiable (g,f) := by
  cases hit : select g f with
  | none => simp [step,hit]
  | some p => simpa [step,hit,eraseUsing] using (Peel.close_sat (g,outside p f)).trans (remove_exact (select_ready hit))

theorem step_sublist (g : Equations) (f : CNF Nat) : (step g f).Sublist f := by
  cases hit : select g f with
  | none => simp [step,hit]
  | some p =>
    rw [step,hit,Option.elim_some]
    exact (Peel.close_sublist _).trans List.filter_sublist

private theorem step_shrinks {g : Equations} {f : CNF Nat} {p : Move} (hit : select g f = some p) :
    (step g f).length < f.length := by
  obtain ⟨_,_,used,_,_,_⟩ := ready_parts (select_ready hit)
  have seen : inside p f ≠ [] := by intro no; simp [no] at used
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil (inside p f) seen
  obtain ⟨listed,atHit⟩ := List.mem_filter.mp hr
  have less : (outside p f).length < f.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨r,listed,by simp [atHit]⟩
  simpa only [step,hit,Option.elim_some,eraseUsing] using ((Peel.close_sublist (g,outside p f)).length_le.trans_lt less)

theorem close_stable (s : State) : select s.1 (close s) = none := by
  have done (n : Nat) (f : CNF Nat) (le : f.length ≤ n) :
      select s.1 (((step s.1)^[n]) f) = none := by
    induction n generalizing f with
    | zero =>
      have empty : f = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
      subst f
      cases h : select s.1 [] with
      | none => rfl
      | some p => exact (by have less := step_shrinks h; omega)
    | succ n ih =>
      cases hit : select s.1 f with
      | none =>
        have still : step s.1 f = f := by simp [step,hit]
        rw [Function.iterate_fixed still,hit]
      | some p =>
        rw [Function.iterate_succ_apply]
        exact ih _ (by have less := step_shrinks hit; omega)
  exact done s.2.length s.2 le_rfl

theorem close_sat (s : State) : Satisfiable (s.1,close s) ↔ Satisfiable s := by
  have all (n : Nat) : Satisfiable (s.1,((step s.1)^[n]) s.2) ↔ Satisfiable s := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_sat,ih]
  exact all _

def direct (s : State) : Option Bool := JointHull.decidePrepared (s.1,close s)

def afterSingles (s : State) : State :=
  let p := BlockRepair.afterPairs s
  (p.1,close p)

def afterProjection (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then JointHull.decidePrepared (afterSingles s) else none

def attempt (s : State) : Option Bool :=
  (BlockRepair.direct s).orElse fun _ => (direct s).orElse fun _ => afterProjection s

theorem direct_exact {s : State} {b : Bool} (hit : direct s = some b) : b = true ↔ Satisfiable s :=
  (JointHull.decide_prepared_exact hit).trans (close_sat s)

theorem after_singles_sat {s : State} (thin : Thin s.2) : Satisfiable (afterSingles s) ↔ Satisfiable s :=
  (close_sat _).trans (BlockRepair.after_pairs_sat thin)

theorem after_projection_exact {s : State} {b : Bool} (hit : afterProjection s = some b) :
    b = true ↔ Satisfiable s := by
  unfold afterProjection at hit
  split at hit
  · rename_i yes
    have thin : Thin s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp yes r used)
    exact (JointHull.decide_prepared_exact hit).trans (after_singles_sat thin)
  · contradiction

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  cases prior : BlockRepair.direct s with
  | some v => exact BlockRepair.direct_exact (by simpa [attempt,prior] using hit : BlockRepair.direct s = some b)
  | none =>
    cases h : direct s with
    | none => exact after_projection_exact (by simpa [attempt,prior,h] using hit)
    | some v => exact direct_exact (by simpa [attempt,prior,h] using hit : direct s = some b)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections

