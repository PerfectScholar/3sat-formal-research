import ResidualUnitBankAdaptiveSharedGateMajorityPocketWidthGuardNative
import ResidualBinaryBatch

/-! Reduce a ternary row against the current binary rows, then share the
new binary consequences before testing the remaining ternary rows. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 650000

abbrev Lit := Literal Nat
abbrev Binary (f : CNF Nat) := ∀ r ∈ f,r.length ≤ 2

def single (base : CNF Nat) (left right only : Lit) : Bool :=
  BatchBinary.pairPossible base [[[only]]] left right

theorem single_iff {base : CNF Nat} (bin : Binary base) (left right only : Lit) :
    single base left right only = true ↔ ∃ a : Nat → Bool,
      base.eval a = true ∧ left.eval a = false ∧ right.eval a = false ∧ only.eval a = true := by
  have units : ∀ u ∈ ([[[only]]] : BatchBinary.Pool),LocalBinary.Binary u := by
    intro u hu r hr
    simp only [List.mem_singleton] at hu
    subst u
    simp only [List.mem_singleton] at hr
    subst r
    simp
  have cover : BatchBinary.Covers [[[only]]] [[only]] := by simp [BatchBinary.Covers]
  have exact_ := BatchBinary.pairPossible_iff bin units cover left right
  simpa [single,CNF.eval_append,CNF.eval_cons,Clause.eval_cons,Bool.and_eq_true,and_assoc,and_left_comm,
    and_comm] using exact_

def cut (base : CNF Nat) : Clause Nat → Clause Nat
  | [a,b,c] =>
    if single base a b c then
      if single base a c b then
        if single base b c a then [a,b,c] else [b,c]
      else [a,c]
    else [a,b]
  | r => r

private theorem two_or_three {base : CNF Nat} (bin : Binary base) {a b c : Lit}
    (missing : single base a b c = false) {x : Nat → Bool} (good : base.eval x = true) :
    (a.eval x = true ∨ b.eval x = true ∨ c.eval x = true) ↔
      a.eval x = true ∨ b.eval x = true := by
  constructor
  · rintro (ha | hb | hc)
    · exact .inl ha
    · exact .inr hb
    · by_contra no
      push Not at no
      have checked := (single_iff bin a b c).mpr
        ⟨x,good,Bool.eq_false_iff.mpr no.1,Bool.eq_false_iff.mpr no.2,hc⟩
      simp [missing] at checked
  · intro h
    exact h.imp id Or.inl

theorem cut_exact {base : CNF Nat} (bin : Binary base) (r : Clause Nat)
    {x : Nat → Bool} (good : base.eval x = true) : (cut base r).eval x = r.eval x := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> try rfl
  apply Bool.eq_iff_iff.mpr
  cases ab : single base a b c
  · simpa only [cut,ab,Bool.false_eq_true,ite_false,Clause.eval_cons,Clause.eval_nil,
      Bool.or_false,Bool.or_eq_true] using (two_or_three bin ab good).symm
  cases ac : single base a c b
  · simpa only [cut,ab,ac,ite_true,Bool.false_eq_true,ite_false,Clause.eval_cons,Clause.eval_nil,
      Bool.or_false,Bool.or_eq_true,or_left_comm,or_comm] using (two_or_three bin ac good).symm
  cases bc : single base b c a
  · simpa only [cut,ab,ac,bc,ite_true,Bool.false_eq_true,ite_false,Clause.eval_cons,Clause.eval_nil,
      Bool.or_false,Bool.or_eq_true,or_assoc,or_left_comm,or_comm] using (two_or_three bin bc good).symm
  · simp [cut,ab,ac,bc]

theorem cut_sublist (base : CNF Nat) (r : Clause Nat) : (cut base r).Sublist r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> try exact List.Sublist.refl _
  cases ab : single base a b c
  · simp [cut,ab]
  cases ac : single base a c b
  · simp [cut,ab,ac]
  cases bc : single base b c a
  · simp [cut,ab,ac,bc]
  · simp [cut,ab,ac,bc]

theorem cut_keeps_short (base : CNF Nat) {r : Clause Nat} (small : r.length ≤ 2) : cut base r = r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> simp_all [cut]

theorem cut_change_width (base : CNF Nat) {r : Clause Nat} (changeRow : cut base r ≠ r) :
    r.length = 3 ∧ (cut base r).length = 2 := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> try exact (changeRow rfl).elim
  by_cases ab : single base a b c = true
  · by_cases ac : single base a c b = true
    · by_cases bc : single base b c a = true
      · exact (changeRow (by simp [cut,ab,ac,bc])).elim
      · simp [cut,ab,ac,bc]
    · simp [cut,ab,ac]
  · simp [cut,ab]

private theorem lit_majority (l : Lit) (x y z : Nat → Bool) :
    l.eval (fun v => BoundaryStates.majority (x v) (y v) (z v)) =
      BoundaryStates.majority (l.eval x) (l.eval y) (l.eval z) := by
  obtain ⟨v,sign⟩ := l
  cases sign <;> cases hx : x v <;> cases hy : y v <;> cases hz : z v <;>
    simp [Literal.eval,BoundaryStates.majority,hx,hy,hz]

theorem unchanged_obstruction {base : CNF Nat} (bin : Binary base) (a b c : Lit)
    (fixed : cut base [a,b,c] = [a,b,c]) :
    ¬ BoundaryStates.MajorityClosed (fun x => (base ++ [[a,b,c]]).eval x = true) := by
  have ab : single base a b c = true := by cases h : single base a b c <;> simp_all [cut]
  have ac : single base a c b = true := by cases h : single base a c b <;> simp_all [cut]
  have bc : single base b c a = true := by cases h : single base b c a <;> simp_all [cut]
  obtain ⟨x,hx,xa,xb,xc⟩ := (single_iff bin a b c).mp ab
  obtain ⟨y,hy,ya,yc,yb⟩ := (single_iff bin a c b).mp ac
  obtain ⟨z,hz,zb,zc,za⟩ := (single_iff bin b c a).mp bc
  intro closed
  have mid := closed x y z (by simp [CNF.eval_append,CNF.eval_cons,Clause.eval_cons,hx,xc])
    (by simp [CNF.eval_append,CNF.eval_cons,Clause.eval_cons,hy,yb])
    (by simp [CNF.eval_append,CNF.eval_cons,Clause.eval_cons,hz,za])
  let m v := BoundaryStates.majority (x v) (y v) (z v)
  have ma : a.eval m = false := (lit_majority ..).trans (BoundaryStates.majorityFirstSecond _ _ _ _ xa ya)
  have mb : b.eval m = false := (lit_majority ..).trans (BoundaryStates.majorityFirstThird _ _ _ _ xb zb)
  have mc : c.eval m = false := (lit_majority ..).trans (BoundaryStates.majoritySecondThird _ _ _ _ yc zc)
  have row : Clause.eval m [a,b,c] = true :=
    (CNF.eval_eq_true_iff ..).mp mid [a,b,c] (List.mem_append_right _ (by simp))
  simp only [Clause.eval_cons,Clause.eval_nil,ma,mb,mc,Bool.false_or,Bool.false_eq_true] at row

theorem unchanged_excludes_projection {base : CNF Nat} (bin : Binary base) (a b c : Lit)
    (fixed : cut base [a,b,c] = [a,b,c]) (g : CNF Nat) (names : List Nat) (gBinary : Binary g) :
    ¬ ∀ x : Nat → Bool, GuardedCoreProjection.Projects g names x ↔ (base ++ [[a,b,c]]).eval x = true := by
  intro repr
  apply unchanged_obstruction bin a b c fixed
  intro x y z hx hy hz
  exact (repr _).mp (BinaryCoreSummary.projected_majority g names gBinary x y z
    ((repr _).mpr hx) ((repr _).mpr hy) ((repr _).mpr hz))

theorem cut_short_iff_majority {base : CNF Nat} (bin : Binary base) (a b c : Lit) :
    (cut base [a,b,c]).length ≤ 2 ↔
      BoundaryStates.MajorityClosed (fun x => (base ++ [[a,b,c]]).eval x = true) := by
  constructor
  · intro short
    let g : CNF Nat := base ++ [cut base [a,b,c]]
    have width : Binary g := by
      intro r hr
      rcases List.mem_append.mp hr with early | last
      · exact bin r early
      · obtain rfl := List.mem_singleton.mp last
        exact short
    have same (x : Nat → Bool) : g.eval x = (base ++ [[a,b,c]]).eval x := by
      by_cases live : base.eval x = true
      · simp only [g,CNF.eval_append,CNF.eval_cons,CNF.eval_nil,Bool.and_true,live,Bool.true_and,
          cut_exact bin [a,b,c] live]
      · have off := Bool.eq_false_iff.mpr live
        simp only [g,CNF.eval_append,off,Bool.false_and]
    intro x y z hx hy hz
    rw [← same] at hx hy hz ⊢
    exact BinaryCoreSummary.widthTwo_majority g width x y z hx hy hz
  · intro closed
    have changed : cut base [a,b,c] ≠ [a,b,c] := fun fixed => unchanged_obstruction bin a b c fixed closed
    rw [(cut_change_width base changed).2]

def step (f : CNF Nat) : CNF Nat := f.map (cut (CrossDenials.smallRows f))

theorem step_exact (f : CNF Nat) (a : Nat → Bool) : (step f).eval a = f.eval a := by
  let base := CrossDenials.smallRows f
  have small : Binary base := fun r h => of_decide_eq_true (List.mem_filter.mp h).2
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro yes
    have baseGood : base.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r used => by
      obtain ⟨inF,width⟩ := List.mem_filter.mp used
      have hit := yes (cut base r) (List.mem_map_of_mem inF)
      rwa [cut_keeps_short base (of_decide_eq_true width)] at hit
    intro r used
    exact (cut_exact small r baseGood) ▸ yes (cut base r) (List.mem_map_of_mem used)
  · intro yes r used
    obtain ⟨old,listed,rfl⟩ := List.mem_map.mp used
    have baseGood : base.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun s hs => yes s (List.mem_filter.mp hs).1
    rw [cut_exact small old baseGood]
    exact yes old listed

def close (f : CNF Nat) : CNF Nat := step^[f.length] f

theorem close_exact (f : CNF Nat) (a : Nat → Bool) : (close f).eval a = f.eval a := by
  have go (n : Nat) : (step^[n] f).eval a = f.eval a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact go f.length

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  simp only [CNF.Satisfiable,close_exact]

private def weight (r : Clause Nat) : Nat := if 2 < r.length then 1 else 0

private def remaining (f : CNF Nat) : Nat := (f.map weight).sum

private theorem remaining_budget (f : CNF Nat) : remaining f ≤ f.length := by
  induction f with
  | nil => rfl
  | cons r rs ih =>
    have bound : weight r ≤ 1 := by unfold weight; split <;> omega
    change weight r + remaining rs ≤ rs.length + 1
    omega

private theorem count_change (base : CNF Nat) (f : CNF Nat) :
    remaining (f.map (cut base)) ≤ remaining f ∧
      (f.map (cut base) ≠ f → remaining (f.map (cut base)) < remaining f) := by
  induction f with
  | nil => exact ⟨le_rfl,fun ne => (ne rfl).elim⟩
  | cons r rs ih =>
    change weight (cut base r) + remaining (rs.map (cut base)) ≤ weight r + remaining rs ∧
      (cut base r :: rs.map (cut base) ≠ r :: rs →
        weight (cut base r) + remaining (rs.map (cut base)) < weight r + remaining rs)
    by_cases same : cut base r = r
    · rw [same]
      exact ⟨Nat.add_le_add_left ih.1 _,fun ne => Nat.add_lt_add_left (ih.2 (fun h => ne (by rw [h]))) _⟩
    · obtain ⟨before,after⟩ := cut_change_width base same
      have old : weight r = 1 := by simp [weight,before]
      have new : weight (cut base r) = 0 := by simp [weight,after]
      have rest := ih.1
      omega

theorem close_fixed (f : CNF Nat) : step (close f) = close f := by
  have finish (n : Nat) (g : CNF Nat) (fuel : remaining g ≤ n) : step (step^[n] g) = step^[n] g := by
    induction n generalizing g with
    | zero =>
      change step g = g
      by_contra changed
      have drop := (count_change _ g).2 changed
      omega
    | succ n ih =>
      by_cases fixed : step g = g
      · simp only [Function.iterate_fixed fixed,fixed]
      · rw [Function.iterate_succ_apply]
        have drop : remaining (step g) < remaining g := (count_change _ g).2 fixed
        exact ih (step g) (by omega)
  exact finish f.length f (remaining_budget f)

private theorem row_eq_of_map_eq {f : CNF Nat} {select : Clause Nat → Clause Nat}
    (mapEq : f.map select = f) {r : Clause Nat} (used : r ∈ f) : select r = r := by
  induction f with
  | nil => simp at used
  | cons s ss ih =>
    obtain ⟨head,tail⟩ := List.cons.inj mapEq
    rcases List.mem_cons.mp used with rfl | rest
    · exact head
    · exact ih tail rest

theorem close_row_obstruction (f : CNF Nat) (a b c : Lit) (used : [a,b,c] ∈ close f) :
    ¬ BoundaryStates.MajorityClosed
      (fun x => (CrossDenials.smallRows (close f) ++ [[a,b,c]]).eval x = true) := by
  have small : Binary (CrossDenials.smallRows (close f)) := fun r h => of_decide_eq_true (List.mem_filter.mp h).2
  exact unchanged_obstruction small a b c (row_eq_of_map_eq (close_fixed f) used)

def guarded (p : Query) : CNF Nat := close (frame p ++ guards p)

theorem guarded_exact (p : Query) (a : Nat → Bool) :
    (guarded p).eval a = true ↔ (frame p).eval a = true ∧ (guards p).eval a = true := by
  rw [guarded,close_exact,CNF.eval_append,Bool.and_eq_true]

theorem guarded_sat_iff (p : Query) (wide : ∀ c ∈ frame p,c.length ≤ 3) :
    (guarded p).Satisfiable ↔ ∃ a : Nat → Bool, feasible (realize p.1 p.2 a) = true := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨full,kept⟩ := (guarded_exact p a).mp model
    exact ⟨a,(feasible_exact _).mpr ⟨guards_cover_width wide kept,a,(realized_eval p a).mpr full⟩⟩
  · rintro ⟨a,good⟩
    obtain ⟨width,b,model⟩ := (feasible_exact _).mp good
    -- A witness for the realized plan must be composed with the names it kept frozen.
    let active := (realize p.1 p.2 a).2.2
    let x := compose p.1.2.1 active b
    have full : (frame p).eval x = true := by
      rw [frame,trim_exact,show (openAll p.1 p.2).1 = p.1.1 from rfl]
      have original : p.1.1.eval x = true := (trim_exact _ _).mp model
      have same : compose (openAll p.1 p.2).2.1 (openAll p.1 p.2).2.2 x = x := by
        funext v
        change compose p.1.2.1 (p.1.2.2 ++ p.2) x v = x v
        by_cases yes : v ∈ p.1.2.2 ++ p.2
        · simp [compose,yes]
        · have off : v ∉ active := fun used =>
            yes ((List.mem_append.mp used).elim (List.mem_append_left _) (fun h =>
              List.mem_append_right _ (List.mem_filter.mp h).1))
          simp [x,compose,yes,off]
      rwa [same]
    have kept : (guards p).eval x = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r used
      obtain ⟨body,_,rfl⟩ := List.mem_map.mp used
      have earlier := (CNF.eval_eq_true_iff ..).mp (width_forces_guards (p := p) (a := a) width) _ used
      obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp earlier
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hl)
      have off : q.1 ∉ p.1.2.2 := by simpa using (List.mem_filter.mp hq).2
      have agrees : a q.1 = p.1.2.1.contains q.1 := on
      have frozen : q.1 ∉ active := by simp [active,realize,changed,off,agrees]
      exact (Clause.eval_eq_true_iff ..).mpr ⟨_,hl,by simp [x,compose,frozen]⟩
    exact ⟨x,(guarded_exact p x).mpr ⟨full,kept⟩⟩

def guardModel (p : Query) := BinaryFrameMonomials.center (guarded p)

def pickGuarded (p : Query) : Option Plan :=
  if NAE.SharedSelectors.widthCheck (frame p) && BinaryCells.binary (guarded p) then
    if (guarded p).eval (guardModel p).contains then some (realize p.1 p.2 (guardModel p).contains) else none
  else none

theorem pickGuarded_result {p : Query} {s : Plan} (hit : pickGuarded p = some s) : feasible s = true := by
  unfold pickGuarded at hit
  split at hit
  · rename_i ready
    split at hit
    · rename_i tested
      obtain rfl := Option.some.inj hit.symm
      have wide := (ScopeProjection.width_iff _).mp (Bool.and_eq_true_iff.mp ready).1
      obtain ⟨full,keep⟩ := (guarded_exact p _).mp tested
      exact (feasible_exact _).mpr ⟨guards_cover_width wide keep,_,(realized_eval p _).mpr full⟩
    · contradiction
  · contradiction

theorem pickGuarded_complete {p : Query} (wide : ∀ c ∈ frame p,c.length ≤ 3) (bin : Binary (guarded p))
    (possible : (guarded p).Satisfiable) : ∃ s,pickGuarded p = some s := by
  have good : (guarded p).eval (guardModel p).contains = true := by
    unfold guardModel
    rw [BinaryFrameMonomials.center_reads]
    exact TwoSAT.eval_assignment_of_satisfiable bin possible
  have ready := Bool.and_eq_true_iff.mpr ⟨(ScopeProjection.width_iff _).mpr wide,(BinaryCells.binary_iff _).mpr bin⟩
  exact ⟨realize p.1 p.2 (guardModel p).contains,by simp only [pickGuarded,ready,ite_true,good]⟩

def run (f : CNF Nat) : Option Bool :=
  let s := close f
  (BinaryCells.outcome s).orElse (fun _ => (Schedule.run s).orElse (fun _ => Schedule.run f))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  have direct {b : Bool} (h : BinaryCells.outcome (close f) = some b) : b = true ↔ f.Satisfiable := by
    cases b
    · exact ⟨Bool.noConfusion,fun yes => (BinaryCells.outcome_negative h ((close_sat f).mpr yes)).elim⟩
    · exact ⟨fun _ => (close_sat f).mp (BinaryCells.outcome_positive h),fun _ => rfl⟩
  exact BinaryTorsoPath.Mixed.orElse_sound (fun _ reply => direct reply)
    (fun _ reply => BinaryTorsoPath.Mixed.orElse_sound
      (fun _ answer => (Schedule.run_exact answer).trans (close_sat f)) (fun _ answer => Schedule.run_exact answer) reply) hit

theorem run_keeps_previous {f : CNF Nat} {b : Bool} (prior : Schedule.run f = some b) : run f = some b := by
  have returns : ∃ q,run f = some q := by
    unfold run
    cases first : BinaryCells.outcome (close f) with
    | some q => exact ⟨q,by simp [first]⟩
    | none =>
      cases shorter : Schedule.run (close f) with
      | some q => exact ⟨q,by simp [first,shorter]⟩
      | none => exact ⟨b,by simp [first,shorter,prior]⟩
  obtain ⟨q,answer⟩ := returns
  have agree := (run_exact answer).trans (Schedule.run_exact prior).symm
  rwa [Bool.eq_iff_iff.mpr agree] at answer

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening
