import ResidualLocalHornProjection

namespace CanonicalResidual.LocalClauseRepair.HornProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open BinaryProjection (Allowed WidthThree family family_surface learned_exact phaseTables learned shape shape_exact
  replaceWith replacement_of_exact bits)
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle vertices vertices_mem)
open TwoTerminal (mem_outside)

set_option maxRecDepth 6500
set_option maxHeartbeats 1300000
attribute [local irreducible] family phaseTables learned PinSummary.ExteriorScope.GuardImplicationTable.build

abbrev Plan := List Oracle × CNF Nat

def prepare (q : Job) : Plan :=
  let ps := family q
  (phaseTables q ps,rawWith q ps)

def chooseRow (tables : List Oracle) (sign : Bool) (r : Clause Nat) : Option (Clause Nat) :=
  (options sign r).find? (learned tables)

def reports (plan : Plan) (sign : Bool) : List (Option (Clause Nat)) :=
  plan.2.map (chooseRow plan.1 sign)

def assemble (rs : List (Option (Clause Nat))) : Option (CNF Nat) :=
  if rs.all Option.isSome then some (rs.filterMap id) else none

def compile (plan : Plan) (sign : Bool) : Option (CNF Nat) := assemble (reports plan sign)

theorem choice_sound {os : List Oracle} {s : Bool} {r c : Clause Nat}
    (answer : chooseRow os s r = some c) :
    c ⊆ r ∧ AtMostOne s c ∧ learned os c = true := by
  have found := List.mem_of_find?_eq_some answer
  have check := List.find?_some answer
  exact ⟨(options_rows found).1,(options_rows found).2,check⟩

theorem choice_complete {os : List Oracle} {s : Bool} {r c : Clause Nat}
    (used : c ∈ options s r) (holds : learned os c = true) :
    (chooseRow os s r).isSome = true := by
  cases found : chooseRow os s r with
  | some k => rfl
  | none => exact ((List.find?_eq_none.mp found) c used holds).elim

theorem assemble_exact {rs : List (Option (Clause Nat))} {g : CNF Nat} :
    assemble rs = some g ↔ rs.all Option.isSome = true ∧ rs.filterMap id = g := by
  cases h : rs.all Option.isSome <;> simp [assemble,h]

theorem compile_rows {plan : Plan} {s : Bool} {g : CNF Nat} (answer : compile plan s = some g)
    {c : Clause Nat} (used : c ∈ g) : ∃ r ∈ plan.2, chooseRow plan.1 s r = some c := by
  have exactRows := (assemble_exact.mp answer).2
  have listed : c ∈ (reports plan s).filterMap id := exactRows.symm ▸ used
  obtain ⟨o,ho,h⟩ := List.mem_filterMap.mp listed
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ho
  exact ⟨r,hr,h⟩

theorem compile_covers {plan : Plan} {s : Bool} {g : CNF Nat} (answer : compile plan s = some g)
    {r : Clause Nat} (used : r ∈ plan.2) : ∃ c ∈ g, chooseRow plan.1 s r = some c := by
  obtain ⟨passed,eq⟩ := assemble_exact.mp answer
  have inReport : chooseRow plan.1 s r ∈ reports plan s := List.mem_map_of_mem used
  have yes := List.all_eq_true.mp passed _ inReport
  cases found : chooseRow plan.1 s r with
  | none => simp [found] at yes
  | some c =>
    have inList : c ∈ (reports plan s).filterMap id := List.mem_filterMap.mpr ⟨_,inReport,found⟩
    exact ⟨c,eq ▸ inList,rfl⟩

theorem compile_width {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    {s : Bool} {g : CNF Nat} (answer : compile (prepare q) s = some g) : ∀ r ∈ g, r.length ≤ 16 := by
  intro c used
  obtain ⟨r,hr,chosen⟩ := compile_rows answer used
  have listed := List.mem_of_find?_eq_some chosen
  have thin : c.length ≤ r.length := by
    rcases List.mem_cons.mp listed with same | more
    · rw [same]
      exact List.length_filter_le _ _
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp more
      have inside : l ∈ r := (List.mem_filter.mp hl).1
      have positive : l.2 = s := beq_iff_eq.mp (List.mem_filter.mp hl).2
      have cut : (common s r).length < r.length := List.length_filter_lt_length_iff_exists.mpr
        ⟨l,inside,by simp [positive]⟩
      exact Nat.succ_le_of_lt cut
  exact thin.trans (raw_width three short r hr)

theorem compile_exact {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    {s : Bool} {g : CNF Nat} (answer : compile (prepare q) s = some g) (a : Nat → Bool) :
    g.eval a = true ↔ Allowed q a := by
  constructor
  · intro good
    apply (raw_exact q a).mp
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    obtain ⟨c,hc,result⟩ := compile_covers answer used
    obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp good c hc)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(choice_sound result).1 hl,bit⟩
  · intro feasible
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    obtain ⟨r,_,choice⟩ := compile_rows answer used
    have forced : learned (phaseTables q (family q)) c = true := (choice_sound choice).2.2
    exact (learned_exact (q := q) three short c).mp forced a feasible

theorem compile_characterizes_closure {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    (s : Bool) : (compile (prepare q) s).isSome = true ↔ Closed s (Allowed q) := by
  constructor
  · intro admitted
    cases answer : compile (prepare q) s with
    | none => simp [answer] at admitted
    | some g =>
      have structural : ∀ r ∈ g, AtMostOne s r := by
        intro r used
        obtain ⟨_,_,choice⟩ := compile_rows answer used
        exact (choice_sound choice).2.1
      intro a b ha hb
      exact (compile_exact three short answer _).mp (one_sign_closed structural a b
        ((compile_exact three short answer a).mpr ha) ((compile_exact three short answer b).mpr hb))
  · intro closed
    have complete : (reports (prepare q) s).all Option.isSome = true := by
      apply List.all_eq_true.mpr
      intro result used
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
      have necessary : ∀ a, Allowed q a → r.eval a = true :=
        fun a yes => (CNF.eval_eq_true_iff ..).mp ((raw_exact q a).mpr yes) r hr
      obtain ⟨c,eligible,holds⟩ := horn_weakening closed necessary
      have check := (learned_exact (q := q) three short c).mpr holds
      exact choice_complete eligible check
    simp [compile,assemble,complete]

private theorem unionAt_sources {n : Nat} {ps : Profiles} {c : Clause Nat} {l : Literal Nat}
    (used : c ∈ unionAt n ps) (reads : l ∈ c) : ∃ p ∈ ps, ∃ r ∈ p, l ∈ r := by
  induction n generalizing ps c with
  | zero =>
    obtain rfl := List.mem_singleton.mp used
    simp at reads
  | succ n ih =>
    cases ps with
    | nil =>
      obtain rfl := List.mem_singleton.mp used
      simp at reads
    | cons p ps =>
      obtain ⟨r,hr,rest⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp rest
      rcases List.mem_append.mp (List.mem_dedup.mp reads) with lft | rgt
      · exact ⟨p,List.mem_cons_self,r,hr,lft⟩
      · obtain ⟨g,hg,s,hs,hl⟩ := ih ht rgt
        exact ⟨g,List.mem_cons_of_mem _ hg,s,hs,hl⟩

theorem raw_names {q : Job} (three : q.2.length = 3) {r : Clause Nat}
    (used : r ∈ rawWith q (family q)) {l : Literal Nat} (hl : l ∈ r) : l.1 ∈ q.1.vars := by
  rcases List.mem_append.mp used with external | inner
  · exact CNF.mem_vars.mpr ⟨r,(mem_outside.mp (List.mem_filter.mp external).1).1,l.2,by simpa using hl⟩
  · obtain ⟨p,hp,s,hs,reads⟩ := unionAt_sources inner hl
    have onSurface := family_surface three hp (CNF.mem_vars.mpr ⟨s,hs,l.2,by simpa using reads⟩)
    exact ((BinaryProjection.mem_surface q _).mp onSurface).1

def canonical (q : Job) (g : CNF Nat) : CNF Nat :=
  let order := vertices q.1
  (g.map (fun r => order.filter r.contains)).dedup

theorem canonical_of_scope {q : Job} {g : CNF Nat}
    (inside : ∀ r ∈ g, ∀ l ∈ r, l.1 ∈ q.1.vars) (a : Nat → Bool) :
    (canonical q g).eval a = true ↔ g.eval a = true := by
  have row_eq (r : Clause Nat) (used : r ∈ g) :
      Clause.eval a ((vertices q.1).filter r.contains) = true ↔ r.eval a = true := by
    simp only [Clause.eval_eq_true_iff,List.mem_filter,List.contains_iff_mem]
    constructor
    · rintro ⟨l,⟨_,hl⟩,bit⟩
      exact ⟨l,hl,bit⟩
    · rintro ⟨l,hl,bit⟩
      exact ⟨l,⟨(vertices_mem ..).mpr (inside r used l hl),hl⟩,bit⟩
  simp only [canonical,CNF.eval_eq_true_iff,List.mem_dedup,List.forall_mem_map]
  exact forall_congr' fun r => forall_congr' fun used => by
    simpa only [Clause.eval_eq_true_iff] using row_eq r used

theorem canonical_exact {q : Job} (three : q.2.length = 3) {s : Bool} {g : CNF Nat}
    (answer : compile (prepare q) s = some g) (a : Nat → Bool) :
    (canonical q g).eval a = true ↔ g.eval a = true := by
  apply canonical_of_scope _ a
  intro r used l reads
  obtain ⟨c,hc,choice⟩ := compile_rows answer used
  exact raw_names three hc ((choice_sound choice).1 reads)

def candidate (q : Job) (plan : Plan) (s : Bool) : Option (CNF Nat) :=
  ((compile plan s).map (fun g => replaceWith q (canonical q g))).filter
    (fun h => decide (bits h < bits q.1))

def project (q : Job) : Option (CNF Nat) :=
  if shape q then
    let plan := prepare q
    (candidate q plan true).orElse (fun _ => candidate q plan false)
  else none

theorem candidate_exact {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    {s : Bool} {g : CNF Nat} (answer : candidate q (prepare q) s = some g) (a : Nat → Bool) :
    bits g < bits q.1 ∧ ((g.eval a = true) ↔
      ∃ b : Nat → Bool, q.1.eval b = true ∧ ∀ v ∉ scope q.2, b v = a v) := by
  cases selected : compile (prepare q) s with
  | none => simp [candidate,selected] at answer
  | some h =>
    have result : replaceWith q (canonical q h) = g ∧ bits g < bits q.1 := by
      simpa [candidate,selected] using answer
    refine ⟨result.2,?_⟩
    rw [← result.1]
    exact replacement_of_exact three (fun b => (canonical_exact three selected b).trans
      (compile_exact three short selected b)) a

theorem project_exact {q : Job} {g : CNF Nat} (answer : project q = some g) (a : Nat → Bool) :
    bits g < bits q.1 ∧ ((g.eval a = true) ↔
      ∃ b : Nat → Bool, q.1.eval b = true ∧ ∀ v ∉ scope q.2, b v = a v) := by
  cases admitted : shape q with
  | false => simp [project,admitted] at answer
  | true =>
    obtain ⟨syntaxOk,short⟩ := (shape_exact q).mp admitted
    cases first : candidate q (prepare q) true with
    | none =>
      exact candidate_exact syntaxOk.length_eq short (by simpa [project,admitted,first] using answer) a
    | some h =>
      have same : h = g := by simpa [project,admitted,first] using answer
      exact candidate_exact syntaxOk.length_eq short (first.trans (congrArg some same)) a

theorem project_sat {q : Job} {g : CNF Nat} (answer : project q = some g) :
    g.Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,complete,_⟩ := (project_exact answer a).2.mp model
    exact ⟨b,complete⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(project_exact answer a).2.mpr ⟨a,model,fun _ _ => rfl⟩⟩

def pick (f : CNF Nat) : Option (CNF Nat) := f.findSome? (fun r => project (f,r))

def step (f : CNF Nat) : CNF Nat := (pick f).getD f

def saturate (f : CNF Nat) : CNF Nat := step^[bits f] f

theorem pick_decreases {f g : CNF Nat} (chosen : pick f = some g) : bits g < bits f := by
  obtain ⟨r,_,hr⟩ := List.exists_of_findSome?_eq_some chosen
  exact (project_exact hr (fun _ => false)).1

theorem step_exact (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases chosen : pick f with
  | none => simp [step,chosen]
  | some g =>
    obtain ⟨r,_,hr⟩ := List.exists_of_findSome?_eq_some chosen
    simpa [step,chosen] using project_sat hr

theorem step_bits (f : CNF Nat) : bits (step f) ≤ bits f := by
  cases chosen : pick f with
  | none => simp [step,chosen]
  | some g => simpa [step,chosen] using Nat.le_of_lt (pick_decreases chosen)

theorem iteration_bits (f : CNF Nat) (n : Nat) : bits (step^[n] f) ≤ bits f := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_bits _).trans ih

theorem saturate_exact (f : CNF Nat) : (saturate f).Satisfiable ↔ f.Satisfiable := by
  have invariant (n : Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact _).trans ih
  exact invariant _

theorem saturate_fixed (f : CNF Nat) : step (saturate f) = saturate f := by
  have descend (n : Nat) (g : CNF Nat) (fuel : bits g ≤ n) : step (step^[n] g) = step^[n] g := by
    induction n generalizing g with
    | zero =>
      change step g = g
      cases chosen : pick g with
      | none => simp [step,chosen]
      | some h => have shorter := pick_decreases chosen; omega
    | succ n ih =>
      cases chosen : pick g with
      | none =>
        have stop : step g = g := by simp [step,chosen]
        rwa [Function.iterate_fixed stop]
      | some h =>
        have shorter : bits (step g) < bits g := by simpa [step,chosen] using pick_decreases chosen
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact descend (bits f) f le_rfl

end CanonicalResidual.LocalClauseRepair.HornProjection
