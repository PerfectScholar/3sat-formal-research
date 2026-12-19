import ResidualAffinePairEquationNative

/-! Delete all clauses touched by a shared affine translation when its two choices cover every affine model. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable deny deny_exact)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions translated)

abbrev Support := List Nat
abbrev Denials := Equations × Equations

def shift (ns : Support) (a : Nat → Bool) (v : Nat) : Bool := ns.contains v + a v

def homogeneous (g : Equations) (ns : Support) : Bool :=
  g.all fun e => !((e.vars.map ns.contains).sum)

def touched (ns : Support) (r : Clause Nat) : Bool := r.any fun l => ns.contains l.1

def inside (ns : Support) (f : CNF Nat) : CNF Nat := f.filter (touched ns)

def outside (ns : Support) (f : CNF Nat) : CNF Nat := f.filter fun r => !(touched ns r)

def turnRow (ns : Support) (r : Clause Nat) : Clause Nat :=
  r.map fun l => (l.1,ns.contains l.1 + l.2)

def entry (ns : Support) (r : Clause Nat) : Denials :=
  (deny r,deny (turnRow ns r))

def compatible (g : Equations) (rows : List Denials) : Bool :=
  rows.all fun p => rows.all fun q => !XORSAT.solve (g ++ p.1 ++ q.2)

def covers (g : Equations) (ns : Support) (f : CNF Nat) : Bool :=
  compatible g (f.map (entry ns))

def ready (g : Equations) (f : CNF Nat) (ns : Support) : Bool :=
  let localRows := inside ns f
  (!localRows.isEmpty && homogeneous g ns) && covers g ns localRows

theorem homogeneous_exact (g : Equations) (ns : Support) :
    homogeneous g ns = true ↔ (directions g).Holds ns.contains := by
  simp only [homogeneous,List.all_eq_true,Bool.not_eq_true',directions,AffineSystem.Holds,List.forall_mem_map]
  rfl

theorem shift_model {g : Equations} {ns : Support} {a : Nat → Bool}
    (base : g.Holds a) (valid : homogeneous g ns = true) : g.Holds (shift ns a) := by
  have same : (fun v => shift ns a v + a v) = ns.contains := by
    funext v
    unfold shift
    cases ns.contains v <;> cases a v <;> decide
  apply (translated g a _ base).mpr
  rw [same]
  exact (homogeneous_exact g ns).mp valid

theorem turn_row_exact (ns : Support) (r : Clause Nat) (a : Nat → Bool) :
    (turnRow ns r).eval a = r.eval (shift ns a) := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    simp only [turnRow,List.map_cons,Clause.eval_cons]
    rw [show Clause.eval a (r.map fun t : Literal Nat => (t.1,ns.contains t.1 + t.2)) =
      Clause.eval (shift ns a) r from ih]
    congr 1
    rcases l with ⟨v,b⟩
    change (a v == (ns.contains v + b)) = ((ns.contains v + a v) == b)
    cases ns.contains v <;> cases a v <;> cases b <;> decide

theorem outside_invariant (ns : Support) (f : CNF Nat) (a : Nat → Bool) :
    (outside ns f).eval (shift ns a) = (outside ns f).eval a := by
  apply CNF.eval_congr
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  have clear : ns.contains v = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have hit : touched ns r = true := List.any_eq_true.mpr ⟨(v,b),hl,yes⟩
    have rejected := (List.mem_filter.mp hr).2
    simp [hit] at rejected
  change ns.contains v + a v = a v
  rw [clear]
  cases a v <;> decide

theorem compatible_exact (g : Equations) (rows : List Denials) :
    compatible g rows = true ↔
      ∀ p ∈ rows, ∀ q ∈ rows, ¬ ∃ a, g.Holds a ∧ p.1.Holds a ∧ q.2.Holds a := by
  have form (p q : Denials) (a : Nat → Bool) :
      (g ++ p.1 ++ q.2).Holds a ↔ g.Holds a ∧ p.1.Holds a ∧ q.2.Holds a := by
    simp only [AffineSystem.Holds,List.forall_mem_append,and_assoc]
  simp only [compatible,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,form]

theorem covers_exact (g : Equations) (ns : Support) (f : CNF Nat) :
    covers g ns f = true ↔ ∀ a, g.Holds a → f.eval a = true ∨ f.eval (shift ns a) = true := by
  simp only [covers,compatible_exact,List.forall_mem_map,entry,deny_exact,turn_row_exact]
  constructor
  · intro disjoint a base
    cases first : f.eval a
    · right
      apply (CNF.eval_eq_true_iff ..).mpr
      intro q hq
      by_contra miss
      have missing : ¬ ∀ p ∈ f, p.eval a = true := fun pass =>
        Bool.noConfusion (first.symm.trans ((CNF.eval_eq_true_iff ..).mpr pass))
      push Not at missing
      obtain ⟨p,hp,no⟩ := missing
      exact disjoint p hp q hq ⟨a,base,Bool.eq_false_iff.mpr no,Bool.eq_false_iff.mpr miss⟩
    · exact Or.inl rfl
  · rintro choices p hp q hq ⟨a,base,first,second⟩
    rcases choices a base with direct | other
    · exact Bool.noConfusion (first.symm.trans ((CNF.eval_eq_true_iff ..).mp direct p hp))
    · exact Bool.noConfusion (second.symm.trans ((CNF.eval_eq_true_iff ..).mp other q hq))

theorem orientation_conflict (g : Equations) (ns : Support) (f : CNF Nat) :
    covers g ns f = false ↔ ∃ a, g.Holds a ∧ f.eval a = false ∧ f.eval (shift ns a) = false := by
  rw [Bool.eq_false_iff]
  change (¬ covers g ns f = true) ↔ _
  rw [covers_exact]
  push Not
  simp only [← Bool.eq_false_iff]

theorem ready_agree {g : Equations} {f : CNF Nat} {ns ms : Support}
    (affine : ∀ v ∈ XORSAT.labels g, ns.contains v = ms.contains v)
    (ordinary : ∀ v ∈ f.vars, ns.contains v = ms.contains v) :
    ready g f ns = ready g f ms := by
  have onRow (r : Clause Nat) (hr : r ∈ f) (l : Literal Nat) (hl : l ∈ r) :
      ns.contains l.1 = ms.contains l.1 := ordinary l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  have equalInside : inside ns f = inside ms f := by
    apply List.filter_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    simp only [touched,List.any_eq_true]
    exact exists_congr (fun l => and_congr_right (fun hl => by rw [onRow r hr l hl]))
  have equalHom : homogeneous g ns = homogeneous g ms := by
    apply Bool.eq_iff_iff.mpr
    simp only [homogeneous,List.all_eq_true]
    apply forall_congr' (fun e => imp_congr_right (fun used => ?_))
    rw [List.map_congr_left (fun v hv => affine v (XORSAT.mem_labels.mpr ⟨e,used,hv⟩))]
  have equalEntries : (inside ns f).map (entry ns) = (inside ns f).map (entry ms) := by
    apply List.map_congr_left
    intro r used
    have hr := (List.mem_filter.mp used).1
    have mapped : turnRow ns r = turnRow ms r := by
      apply List.map_congr_left
      intro l hl
      rw [onRow r hr l hl]
    simp only [entry,mapped]
  simp only [ready,← equalInside,equalHom,covers,equalEntries]

private theorem reassemble {ns : Support} {f : CNF Nat} {a : Nat → Bool}
    (keep : (outside ns f).eval a = true) (local_ : (inside ns f).eval a = true) : f.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  cases hit : touched ns r
  · exact (CNF.eval_eq_true_iff ..).mp keep r (List.mem_filter.mpr ⟨hr,by simp [hit]⟩)
  · exact (CNF.eval_eq_true_iff ..).mp local_ r (List.mem_filter.mpr ⟨hr,hit⟩)

theorem remove_exact {g : Equations} {f : CNF Nat} {ns : Support} (valid : ready g f ns = true) :
    Satisfiable (g,outside ns f) ↔ Satisfiable (g,f) := by
  have flags := Bool.and_eq_true_iff.mp valid
  have shiftOk := (Bool.and_eq_true_iff.mp flags.1).2
  constructor
  · rintro ⟨a,base,rest⟩
    have local_ := (covers_exact g ns (inside ns f)).mp flags.2 a base
    rcases local_ with direct | switched
    · exact ⟨a,base,reassemble rest direct⟩
    · exact ⟨shift ns a,shift_model base shiftOk,
        reassemble ((outside_invariant ns f a).trans rest) switched⟩
  · rintro ⟨a,base,full⟩
    exact ⟨a,base,(CNF.eval_eq_true_iff ..).mpr (fun r hr =>
      (CNF.eval_eq_true_iff ..).mp full r (List.mem_filter.mp hr).1)⟩

def candidates (f : CNF Nat) : List Support :=
  let names := f.distinctVars
  AffineWidthTwo.supports names ++ (names :: f.map (List.map Prod.fst))

theorem candidate_count (f : CNF Nat) : (candidates f).length =
    2 + f.distinctVars.length + f.distinctVars.length ^ 2 + f.length := by
  simp [candidates,AffineWidthTwo.supports,List.length_flatMap,List.map_const',
    List.sum_replicate,pow_two]
  omega

def select (g : Equations) (f : CNF Nat) : Option Support :=
  (candidates f).find? (ready g f)

def eraseUsing (g : Equations) (f : CNF Nat) (ns : Support) : CNF Nat :=
  Peel.close (g,outside ns f)

def step (g : Equations) (f : CNF Nat) : CNF Nat :=
  (select g f).elim f (eraseUsing g f)

def close (s : State) : CNF Nat := (step s.1)^[s.2.length] s.2

theorem step_sat (g : Equations) (f : CNF Nat) : Satisfiable (g,step g f) ↔ Satisfiable (g,f) := by
  cases hit : select g f with
  | none => simp [step,hit]
  | some ns =>
    have safe : ready g f ns = true := List.find?_some hit
    simpa only [step,hit,Option.elim_some,eraseUsing] using (Peel.close_sat (g,outside ns f)).trans (remove_exact safe)

theorem step_sublist (g : Equations) (f : CNF Nat) : (step g f).Sublist f := by
  cases hit : select g f with
  | none => simp [step,hit]
  | some ns =>
    rw [step,hit,Option.elim_some]
    exact (Peel.close_sublist _).trans List.filter_sublist

private theorem step_shrinks {g : Equations} {f : CNF Nat} {ns : Support} (hit : select g f = some ns) :
    (step g f).length < f.length := by
  have valid : ready g f ns = true := List.find?_some hit
  have used := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1
  have seen : inside ns f ≠ [] := by
    intro no
    simp [no] at used
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil (inside ns f) seen
  obtain ⟨listed,atHit⟩ := List.mem_filter.mp hr
  have shrinks : (outside ns f).length < f.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨r,listed,by simp [atHit]⟩
  simpa only [step,hit,Option.elim_some,eraseUsing] using ((Peel.close_sublist (g,outside ns f)).length_le.trans_lt shrinks)

theorem select_empty (g : Equations) : select g [] = none := by
  apply List.find?_eq_none.mpr
  intro ns _
  simp [ready,inside]

theorem close_stable (s : State) : select s.1 (close s) = none := by
  have done (n : Nat) (f : CNF Nat) (le : f.length ≤ n) :
      select s.1 (((step s.1)^[n]) f) = none := by
    induction n generalizing f with
    | zero =>
      have empty : f = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero le)
      subst f
      exact select_empty s.1
    | succ n ih =>
      cases hit : select s.1 f with
      | none =>
        have still : step s.1 f = f := by simp [step,hit]
        rw [Function.iterate_fixed still,hit]
      | some ns =>
        rw [Function.iterate_succ_apply]
        exact ih _ (by have less := step_shrinks hit; omega)
  exact done s.2.length s.2 le_rfl

theorem close_sat (s : State) : Satisfiable (s.1,close s) ↔ Satisfiable s := by
  have all (n : Nat) : Satisfiable (s.1,((step s.1)^[n]) s.2) ↔ Satisfiable s := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_sat,ih]
  exact all _

def afterPairs (s : State) : State :=
  let p := PairEquation.close (Peel.afterProjection s)
  (p.1,close p)

def afterProjection (s : State) : Option Bool :=
  if s.2.all AffineBinaryAbsorption.binary then JointHull.decidePrepared (afterPairs s) else none

def direct (s : State) : Option Bool := JointHull.decidePrepared (s.1,close s)

def attempt (s : State) : Option Bool := (direct s).orElse fun _ => afterProjection s

theorem after_pairs_sat {s : State} (thin : Thin s.2) : Satisfiable (afterPairs s) ↔ Satisfiable s :=
  (close_sat _).trans ((PairEquation.close_sat _).trans (Peel.after_projection_sat thin))

theorem after_projection_exact {s : State} {b : Bool} (hit : afterProjection s = some b) :
    b = true ↔ Satisfiable s := by
  unfold afterProjection at hit
  split at hit
  · rename_i yes
    have thin : Thin s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp yes r used)
    exact (JointHull.decide_prepared_exact hit).trans (after_pairs_sat thin)
  · contradiction

theorem direct_exact {s : State} {b : Bool} (hit : direct s = some b) : b = true ↔ Satisfiable s :=
  (JointHull.decide_prepared_exact hit).trans (close_sat s)

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) : b = true ↔ Satisfiable s := by
  cases h : direct s with
  | none => exact after_projection_exact (by simpa [attempt,h] using hit)
  | some v => exact direct_exact (by simpa [attempt,h] using hit : direct s = some b)

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair
