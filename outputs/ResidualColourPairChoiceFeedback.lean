import ResidualColourPairChoiceNative

/-! Feed contradictions among forced nonmembers back into the membership formula. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback

open Cslib.Logic.PL Cslib.Complexity
open Erase (Pattern inspect erase)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build precedes)

abbrev Lit := Std.Sat.Literal Nat

def both (off : List Nat) (e : Edge) : Bool := off.contains e.1 && off.contains e.2

def equation (odd : Bool) (e : Edge) : AffineEquation Nat := ⟨[e.1,e.2],odd⟩

def system (p : Pattern) (off : List Nat) : XORSAT.System :=
  (((erase p).2.filter (both off)).map (equation true)) ++
    (((table p).filter (both off)).map (equation false))

def outside (p : Pattern) (z : Nat → Bool) : List Nat :=
  (erase p).1.filter fun v => !z v

def under (p : Pattern) (o : Oracle) (assume : Lit) : List Nat :=
  (erase p).1.filter fun v => precedes o assume (v,false)

def always (p : Pattern) (o : Oracle) : List Nat :=
  (erase p).1.filter fun v => forced o v false

def clashes (p : Pattern) (off : List Nat) : Bool := !XORSAT.solve (system p off)

def trial (p : Pattern) (o : Oracle) (l : Lit) : Bool := clashes p (under p o l)

def dead (p : Pattern) (o : Oracle) : Bool := o.1 || clashes p (always p o)

def denies (z : Nat → Bool) (l : Lit) : Prop := z l.1 ≠ l.2

def pool (p : Pattern) : Clause Nat :=
  (erase p).1.flatMap fun v => [(v,false),(v,true)]

def augment (p : Pattern) (blocked : Clause Nat) : CNF Nat :=
  frame p ++ (blocked.map fun l => [l.negate])

def tick (p : Pattern) (blocked : Clause Nat) : Clause Nat :=
  if blocked == pool p then blocked else
    let o := build (augment p blocked)
    if dead p o then pool p
    else (pool p).filter fun l => blocked.contains l || trial p o l

def run (p : Pattern) (n : Nat) : Clause Nat := (tick p)^[n] []

def close (p : Pattern) : Clause Nat := run p (pool p).length

abbrev State := Bool × Clause Nat

def advance (p : Pattern) (s : State) : State :=
  if s.1 then s else
    let next := tick p s.2
    (next == s.2,next)

def execute (p : Pattern) : Clause Nat := ((advance p)^[(pool p).length] (false,[])).2

def finish (p : Pattern) (f : CNF Nat) : Option Bool :=
  if dead p (build f) then some false
  else if XORSAT.solve (system p (outside p (TwoSAT.assignment f))) then some true else none

def attempt (q : Graph × Nat) : Option Bool :=
  let p := inspect q
  if shape p then finish p (augment p (execute p)) else none

def answerGraph (g : Graph) : Option Bool := g.1.findSome? fun v => attempt (g,v)

theorem both_exact (off : List Nat) (e : Edge) : both off e = true ↔ e.1 ∈ off ∧ e.2 ∈ off := by
  simp [both]

private theorem equation_odd (a : Nat → Bool) (e : Edge) :
    (equation true e).Holds a ↔ a e.1 ≠ a e.2 := by
  unfold equation AffineEquation.Holds
  cases h : a e.1 <;> cases k : a e.2 <;> simp [h,k] <;> decide

private theorem equation_even (a : Nat → Bool) (e : Edge) :
    (equation false e).Holds a ↔ a e.1 = a e.2 := by
  unfold equation AffineEquation.Holds
  cases h : a e.1 <;> cases k : a e.2 <;> simp [h,k] <;> decide

theorem system_exact (p : Pattern) (off : List Nat) (d : Nat → Bool) :
    (system p off).Holds d ↔
      (∀ e ∈ (erase p).2, e.1 ∈ off → e.2 ∈ off → d e.1 ≠ d e.2) ∧
      (∀ e ∈ table p, e.1 ∈ off → e.2 ∈ off → d e.1 = d e.2) := by
  constructor
  · intro holds
    exact ⟨fun e he ha hb => (equation_odd d e).mp (holds _ (List.mem_append.mpr
        (.inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨he,(both_exact ..).mpr ⟨ha,hb⟩⟩))))),
      fun e he ha hb => (equation_even d e).mp (holds _ (List.mem_append.mpr
        (.inr (List.mem_map_of_mem (List.mem_filter.mpr ⟨he,(both_exact ..).mpr ⟨ha,hb⟩⟩)))))⟩
  · rintro ⟨odd,even⟩ r used
    rcases List.mem_append.mp used with edges | pairs
    · obtain ⟨e,seen,rfl⟩ := List.mem_map.mp edges
      obtain ⟨he,test⟩ := List.mem_filter.mp seen
      obtain ⟨ha,hb⟩ := (both_exact ..).mp test
      exact (equation_odd d e).mpr (odd e he ha hb)
    · obtain ⟨e,seen,rfl⟩ := List.mem_map.mp pairs
      obtain ⟨he,test⟩ := List.mem_filter.mp seen
      obtain ⟨ha,hb⟩ := (both_exact ..).mp test
      exact (equation_even d e).mpr (even e he ha hb)

theorem outside_exact (p : Pattern) (z d : Nat → Bool) :
    (system p (outside p z)).Holds d ↔ ResidualSigns p z d := by
  rw [system_exact]
  have mem {v : Nat} : v ∈ outside p z ↔ v ∈ (erase p).1 ∧ z v = false := by
    simp [outside]
  constructor
  · rintro ⟨odd,even⟩
    constructor
    · intro e he a b
      have h := exterior_edge_names he
      exact odd e he (mem.mpr ⟨h.1,a⟩) (mem.mpr ⟨h.2,b⟩)
    · intro e he a b
      have h := table_names he
      exact even e he (mem.mpr ⟨h.1,a⟩) (mem.mpr ⟨h.2,b⟩)
  · rintro ⟨odd,even⟩
    exact ⟨fun e he a b => odd e he (mem.mp a).2 (mem.mp b).2,
      fun e he a b => even e he (mem.mp a).2 (mem.mp b).2⟩

theorem clashes_exact (p : Pattern) (off : List Nat) :
    clashes p off = true ↔ ¬ XORSAT.Satisfiable (system p off) := by
  rw [clashes,Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr (XORSAT.solve_eq_true_iff _)

theorem clashes_mono {p : Pattern} {a b : List Nat} (sub : a ⊆ b) (bad : clashes p a = true) :
    clashes p b = true := by
  apply (clashes_exact ..).mpr
  rintro ⟨d,holds⟩
  obtain ⟨odd,even⟩ := (system_exact p b d).mp holds
  exact (clashes_exact ..).mp bad ⟨d,(system_exact p a d).mpr
    ⟨fun e he h k => odd e he (sub h) (sub k),fun e he h k => even e he (sub h) (sub k)⟩⟩

private theorem implications_valid {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2)
    {l r : Lit} (edge : precedes (build f) l r = true) {z : Nat → Bool}
    (sat : f.eval z = true) (value : z l.1 = l.2) : z r.1 = r.2 :=
  beq_iff_eq.mp ((GuardImplicationTable.precedes_exact width l r).mp edge z sat (beq_iff_eq.mpr value))

theorem trial_sound {p : Pattern} {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {z d : Nat → Bool}
    (sat : f.eval z = true) (fits : ResidualSigns p z d) {l : Lit}
    (bad : trial p (build f) l = true) : denies z l := by
  intro assume
  have sub : under p (build f) l ⊆ outside p z := by
    intro v seen
    obtain ⟨used,goes⟩ := List.mem_filter.mp seen
    have bound : z v = false := implications_valid width goes sat assume
    exact List.mem_filter.mpr ⟨used,by simp [bound]⟩
  have blocks := clashes_mono sub bad
  exact (clashes_exact ..).mp blocks ⟨d,(outside_exact p z d).mpr fits⟩

theorem dead_sound {p : Pattern} {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) {z d : Nat → Bool}
    (sat : f.eval z = true) (fits : ResidualSigns p z d) (bad : dead p (build f) = true) : False := by
  rcases Bool.or_eq_true_iff.mp bad with impossible | wrong
  · exact (GuardImplicationTable.conflict_exact width).mp impossible ⟨z,sat⟩
  · have sub : always p (build f) ⊆ outside p z := by
      intro v seen
      obtain ⟨used,force⟩ := List.mem_filter.mp seen
      refine List.mem_filter.mpr ⟨used,?_⟩
      cases h : z v with
      | false => rfl
      | true =>
        have out : z v = false := implications_valid width force sat h
        simp [h] at out
    exact (clashes_exact ..).mp (clashes_mono sub wrong) ⟨d,(outside_exact p z d).mpr fits⟩

theorem augment_exact (p : Pattern) (blocked : Clause Nat) (z : Nat → Bool) :
    (augment p blocked).eval z = true ↔ (frame p).eval z = true ∧ ∀ l ∈ blocked,denies z l := by
  constructor
  · intro sat
    have all := (CNF.eval_eq_true_iff ..).mp sat
    refine ⟨(CNF.eval_eq_true_iff ..).mpr fun c h => all c (List.mem_append_left _ h),?_⟩
    rintro ⟨v,b⟩ used
    have eval := all ([Std.Sat.Literal.negate ((v,b) : Lit)]) (List.mem_append_right _ (List.mem_map_of_mem used))
    cases b <;> cases h : z v <;> simp_all [denies,Std.Sat.Literal.negate,Clause.eval]
  · rintro ⟨sat,proof⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rcases List.mem_append.mp used with old | new
    · exact (CNF.eval_eq_true_iff ..).mp sat c old
    · obtain ⟨⟨v,b⟩,hit,rfl⟩ := List.mem_map.mp new
      have val := proof (v,b) hit
      cases b <;> cases h : z v <;> simp_all [denies,Std.Sat.Literal.negate,Clause.eval]

theorem augment_width (p : Pattern) (blocked : Clause Nat) : ∀ r ∈ augment p blocked,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with old | new
  · exact frame_width p r old
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp new
    exact (by omega : 1 ≤ 2)

theorem tick_sound {p : Pattern} {blocked : Clause Nat} {z d : Nat → Bool}
    (sat : (augment p blocked).eval z = true) (fits : ResidualSigns p z d) :
    (augment p (tick p blocked)).eval z = true := by
  obtain ⟨frameOk,old⟩ := (augment_exact ..).mp sat
  rw [tick]
  split
  · exact sat
  · dsimp only
    split
    · rename_i wrong
      exact (dead_sound (augment_width p blocked) sat fits wrong).elim
    · apply (augment_exact ..).mpr
      refine ⟨frameOk,fun l used => ?_⟩
      rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp used).2 with inOld | new
      · exact old l (List.contains_iff_mem.mp inOld)
      · exact trial_sound (augment_width p blocked) sat fits new

theorem run_sound {p : Pattern} {z d : Nat → Bool} (sat : (frame p).eval z = true)
    (fits : ResidualSigns p z d) (n : Nat) : (augment p (run p n)).eval z = true := by
  induction n with
  | zero => exact (augment_exact ..).mpr ⟨sat,by simp [run]⟩
  | succ k ih => rw [run,Function.iterate_succ_apply']; exact tick_sound ih fits

theorem tick_sublist (p : Pattern) (blocked : Clause Nat) : (tick p blocked).Sublist (pool p) := by
  unfold tick
  split
  · rename_i eq
    rw [beq_iff_eq.mp eq]
  · dsimp only
    split
    · exact List.Sublist.refl _
    · exact List.filter_sublist

theorem tick_grows {p : Pattern} {blocked : Clause Nat} (sub : blocked.Sublist (pool p)) :
    blocked.Sublist (tick p blocked) := by
  unfold tick
  split
  · exact List.Sublist.refl _
  · dsimp only
    split
    · exact sub
    · apply List.sublist_filter_iff.mpr
      exact ⟨blocked,sub,(List.filter_eq_self.mpr fun l used =>
        Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr used))).symm⟩

private theorem fixed_after (p : Pattern) (n : Nat) (blocked : Clause Nat) (sub : blocked.Sublist (pool p))
    (size : (pool p).length ≤ blocked.length + n) : tick p ((tick p)^[n] blocked) = (tick p)^[n] blocked := by
  induction n generalizing blocked with
  | zero =>
    change tick p blocked = blocked
    have small := (tick_sublist p blocked).length_le
    exact ((tick_grows sub).eq_of_length_le (by omega)).symm
  | succ n ih =>
    by_cases same : tick p blocked = blocked
    · rwa [Function.iterate_fixed same]
    · have bigger : blocked.length < (tick p blocked).length :=
        Nat.lt_of_not_ge fun h => same ((tick_grows sub).eq_of_length_le h).symm
      rw [Function.iterate_succ_apply]
      exact ih _ (tick_sublist ..) (by omega)

theorem close_fixed (p : Pattern) : tick p (close p) = close p :=
  fixed_after p (pool p).length [] (List.nil_sublist _) (by simp)

private theorem advance_projects (p : Pattern) (s : State) (known : s.1 = true → tick p s.2 = s.2) :
    (advance p s).2 = tick p s.2 := by
  by_cases yes : s.1 = true
  · exact (by simpa [advance,yes] using (known yes).symm)
  · simp [advance,yes]

private theorem advance_stable (p : Pattern) (s : State) (known : s.1 = true → tick p s.2 = s.2) :
    (advance p s).1 = true → tick p (advance p s).2 = (advance p s).2 := by
  by_cases yes : s.1 = true
  · simpa [advance,yes] using known yes
  · simp [advance,yes]
    intro eq
    exact congrArg (tick p) eq

theorem execute_eq (p : Pattern) : execute p = close p := by
  have same (i : Nat) :
      let s := (advance p)^[i] (false,[])
      s.2 = run p i ∧ (s.1 = true → tick p s.2 = s.2) := by
    induction i with
    | zero => simp [run]
    | succ i ih =>
      dsimp only at ih ⊢
      rw [Function.iterate_succ_apply',run,Function.iterate_succ_apply']
      refine ⟨(advance_projects _ _ ih.2).trans (congrArg (tick p) ih.1),advance_stable _ _ ih.2⟩
  exact (same (pool p).length).1

theorem finish_exact {p : Pattern} {blocked : Clause Nat} {b : Bool}
    (got : finish p (augment p blocked) = some b) :
    b = true ↔ ∃ z d : Nat → Bool, (augment p blocked).eval z = true ∧ ResidualSigns p z d := by
  rw [finish] at got
  split at got
  · rename_i fail
    obtain rfl := Option.some.inj got
    exact iff_of_false (by decide) (by rintro ⟨z,d,sat,fits⟩; exact dead_sound (augment_width p blocked) sat fits fail)
  · rename_i safe
    split at got
    · rename_i solved
      obtain rfl := Option.some.inj got
      have noConflict : (build (augment p blocked)).1 ≠ true :=
        fun h => safe (Bool.or_eq_true_iff.mpr (.inl h))
      have sat : (augment p blocked).Satisfiable := Classical.byContradiction fun bad =>
        noConflict ((GuardImplicationTable.conflict_exact (augment_width p blocked)).mpr bad)
      obtain ⟨d,holds⟩ := (XORSAT.solve_eq_true_iff _).mp solved
      exact ⟨fun _ => ⟨_,d,TwoSAT.eval_assignment_of_satisfiable (augment_width p blocked) sat,
        (outside_exact ..).mp holds⟩,fun _ => rfl⟩
    · contradiction

theorem attempt_exact {g : Graph} {v : Nat} {b : Bool} (live : v ∈ g.1)
    (got : attempt (g,v) = some b) : b = true ↔ Colourable g 3 := by
  let p := inspect (g,v)
  change (if shape p then finish p (augment p (execute p)) else none) = some b at got
  rw [execute_eq] at got
  split at got
  · rename_i good
    refine (finish_exact got).trans ⟨?_,?_⟩
    · rintro ⟨z,d,sat,fits⟩
      exact (boundary_exact live good).mpr ⟨z,d,((augment_exact ..).mp sat).1,fits⟩
    · intro colour
      obtain ⟨z,d,sat,fits⟩ := (boundary_exact live good).mp colour
      exact ⟨z,d,run_sound sat fits (pool p).length,fits⟩
  · contradiction

theorem answer_graph_exact {g : Graph} {b : Bool} (found : answerGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  obtain ⟨_,live,got⟩ := List.exists_of_findSome?_eq_some found
  exact attempt_exact live got

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback
