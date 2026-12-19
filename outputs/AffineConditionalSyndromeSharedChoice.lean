import AffineConditionalSyndromeWideGridNative

/-! A shared two-way selector implements a common choice across the whole batch. -/
namespace BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice

open Cslib.Logic.PL CanonicalResidual.WideAuxiliary

abbrev Group := Clause Nat × Clause Nat
abbrev Groups := List Group

def row (g : Group) (b : Bool) : Clause Nat := if b then g.2 else g.1

def panel (gs : Groups) (b : Bool) : CNF Nat := gs.map (fun g => row g b)

def independent (gs : Groups) : CNF Nat := gs.map (fun g => g.1 ++ g.2)

def Shared (gs : Groups) (a : Nat → Bool) : Prop := ∃ b : Bool, (panel gs b).eval a = true

def Safe (gs : Groups) : Prop := ∀ a : Nat → Bool, (independent gs).eval a = true ↔ Shared gs a

private theorem clause_append (u v : Clause Nat) (a : Nat → Bool) :
    (u++v).eval a = (u.eval a || v.eval a) := by
  simp only [Clause.eval,List.any_append]

theorem panel_exact (gs : Groups) (b : Bool) (a : Nat → Bool) :
    (panel gs b).eval a = true ↔ ∀ g ∈ gs, (row g b).eval a = true := by
  rw [CNF.eval_eq_true_iff]
  simp only [panel,List.forall_mem_map]

theorem independent_exact (gs : Groups) (a : Nat → Bool) :
    (independent gs).eval a = true ↔ ∀ g ∈ gs, ∃ b : Bool, (row g b).eval a = true := by
  rw [CNF.eval_eq_true_iff]
  simp only [independent,List.forall_mem_map,clause_append,Bool.or_eq_true]
  constructor
  · intro h g hg
    rcases h g hg with yes | yes
    · exact ⟨false,yes⟩
    · exact ⟨true,yes⟩
  · intro h g hg
    obtain ⟨b,yes⟩ := h g hg
    cases b
    · exact Or.inl yes
    · exact Or.inr yes

theorem shared_sound {gs : Groups} {a : Nat → Bool} (good : Shared gs a) :
    (independent gs).eval a = true := by
  obtain ⟨b,has⟩ := good
  exact (independent_exact ..).mpr (fun g hg => ⟨b,(panel_exact ..).mp has g hg⟩)

theorem shared_iff (gs : Groups) (a : Nat → Bool) :
    Shared gs a ↔ (panel gs false).eval a = true ∨ (panel gs true).eval a = true := by
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

def common (head : Clause Nat) (tails : CNF Nat) : Groups :=
  tails.map (Prod.mk head)

theorem common_relation (head : Clause Nat) (tails : CNF Nat) (a : Nat → Bool) :
    (independent (common head tails)).eval a = true ↔ head.eval a = true ∨ tails.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [independent,common,List.map_map,Function.comp_def,List.forall_mem_map,clause_append,Bool.or_eq_true]
  constructor
  · intro h
    by_cases on : head.eval a = true
    · exact Or.inl on
    · exact Or.inr (fun r hr => (h r hr).resolve_left on)
  · rintro (on | all) r hr
    · exact Or.inl on
    · exact Or.inr (all r hr)

theorem common_safe (head : Clause Nat) (tails : CNF Nat) : Safe (common head tails) := by
  intro a
  refine ⟨fun yes => ?_,shared_sound⟩
  rcases (common_relation ..).mp yes with h | tailsModel
  · refine ⟨false,(panel_exact ..).mpr (fun g hg => ?_)⟩
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hg
    exact h
  · refine ⟨true,(panel_exact ..).mpr (fun g hg => ?_)⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hg
    exact (CNF.eval_eq_true_iff ..).mp tailsModel r hr

def commonEncode (x : Nat) (head : Clause Nat) (tails : CNF Nat) : CNF Nat :=
  ((x,true)::head) :: tails.map (fun r => (x,false)::r)

theorem commonEncode_size (x : Nat) (head : Clause Nat) (tails : CNF Nat) :
    (commonEncode x head tails).length = tails.length+1 := by simp [commonEncode]

theorem commonEncode_width {x : Nat} {head : Clause Nat} {tails : CNF Nat} (small : head.length ≤ 2)
    (narrow : ∀ r ∈ tails, r.length ≤ 2) : ∀ r ∈ commonEncode x head tails, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | listed
  · simpa using Nat.succ_le_succ small
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp listed
    simpa using Nat.succ_le_succ (narrow q hq)

private theorem commonEncode_eval (x : Nat) (head : Clause Nat) (tails : CNF Nat) (a : Nat → Bool) :
    (commonEncode x head tails).eval a = true ↔
      (a x = false ∧ head.eval a = true) ∨ (a x = true ∧ tails.eval a = true) := by
  rw [commonEncode,CNF.eval_cons,Bool.and_eq_true,Clause.eval_cons,Bool.or_eq_true,CNF.eval_eq_true_iff]
  simp only [List.forall_mem_map,Clause.eval_cons,Bool.or_eq_true,Literal.eval]
  cases a x <;> simp [CNF.eval_eq_true_iff]

private theorem clause_eval_eq {r : Clause Nat} {a b : Nat → Bool}
    (same : ∀ l ∈ r, a l.1 = b l.1) : r.eval a = r.eval b := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff]
  exact exists_congr (fun l => and_congr_right (fun hl => by rw [same l hl]))

private theorem formula_eval_eq {f : CNF Nat} {a b : Nat → Bool}
    (same : ∀ r ∈ f, ∀ l ∈ r, a l.1 = b l.1) : f.eval a = f.eval b := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff]
  exact forall_congr' (fun r => forall_congr' (fun hr => by rw [clause_eval_eq (same r hr)]))

theorem commonEncode_exact (x : Nat) (head : Clause Nat) (tails : CNF Nat)
    (awayHead : ∀ l ∈ head, l.1 ≠ x) (awayTails : ∀ r ∈ tails, ∀ l ∈ r, l.1 ≠ x)
    (a : Nat → Bool) :
    ExtendsBy (commonEncode x head tails) {x} a ↔ (independent (common head tails)).eval a = true := by
  rw [common_relation]
  have keeps {b : Nat → Bool} (same : ∀ v ≠ x, b v = a v) :
      head.eval b = head.eval a ∧ tails.eval b = tails.eval a :=
    ⟨clause_eval_eq (fun l hl => same l.1 (awayHead l hl)),
      formula_eval_eq (fun r hr l hl => same l.1 (awayTails r hr l hl))⟩
  constructor
  · rintro ⟨b,agree,model⟩
    have ⟨h,t⟩ := keeps (b := b) (fun v hv => agree v (by simp [hv]))
    rcases (commonEncode_eval ..).mp model with ⟨_,on⟩ | ⟨_,on⟩
    · exact Or.inl (h.symm.trans on)
    · exact Or.inr (t.symm.trans on)
  · intro yes
    let b (mode : Bool) := Function.update a x mode
    have off (mode : Bool) (v : Nat) (away : v ≠ x) : b mode v = a v :=
      Function.update_of_ne away ..
    rcases yes with h | t
    · refine ⟨b false,fun v hv => off false v (by simpa using hv),(commonEncode_eval ..).mpr ?_⟩
      exact Or.inl ⟨by simp [b],(keeps (off false)).1.trans h⟩
    · refine ⟨b true,fun v hv => off true v (by simpa using hv),(commonEncode_eval ..).mpr ?_⟩
      exact Or.inr ⟨by simp [b],(keeps (off true)).2.trans t⟩

def guardName (f : CNF Nat) : Nat := WideGrid.opening f.flatten

def activation (f : CNF Nat) : Nat := guardName f+1

def alternate (f : CNF Nat) : Nat := guardName f+2

def challengeWith (p : CNF Nat × (Nat × Nat × Nat)) : Groups :=
  let y := p.2.1
  let z := p.2.2.1
  let w := p.2.2.2
  ([(y,true)],[(y,true)]) :: ([(y,true)],[(w,true)]) :: ([(z,true)],[(y,true)]) ::
    p.1.map (fun r => ([(z,true)],(w,true)::r))

def challenge (f : CNF Nat) : Groups :=
  challengeWith (f,guardName f,activation f,alternate f)

private theorem challenge_independent (f : CNF Nat) (a : Nat → Bool) :
    (independent (challenge f)).eval a = true ↔
      a (guardName f) = true ∧
        (a (activation f) = true ∨ a (alternate f) = true ∨ f.eval a = true) := by
  simp only [challenge,challengeWith,independent,List.map_cons,List.map_map,Function.comp_def,
    List.cons_append,List.nil_append,CNF.eval_cons,Bool.and_eq_true,Clause.eval_cons,
    Clause.eval_nil,Literal.eval,Bool.or_eq_true,Bool.or_false]
  rw [CNF.eval_eq_true_iff]
  simp only [List.forall_mem_map,Clause.eval_cons,Literal.eval,Bool.or_eq_true]
  by_cases y : a (guardName f) = true <;>
    by_cases z : a (activation f) = true <;>
    by_cases w : a (alternate f) = true <;>
    simp [y,z,w,CNF.eval_eq_true_iff]

private theorem first_panel (f : CNF Nat) (a : Nat → Bool) :
    (panel (challenge f) false).eval a = true ↔ a (guardName f) = true ∧ a (activation f) = true := by
  simp only [challenge,challengeWith,panel,row,Bool.false_eq_true,ite_false,List.map_cons,List.map_map,
    Function.comp_def,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.and_eq_true,
    Bool.or_false]
  rw [CNF.eval_eq_true_iff]
  simp only [List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.or_false]
  tauto

private theorem second_panel (f : CNF Nat) (a : Nat → Bool) :
    (panel (challenge f) true).eval a = true ↔ a (guardName f) = true ∧ a (alternate f) = true := by
  simp only [challenge,challengeWith,panel,row,ite_true,List.map_cons,List.map_map,
    Function.comp_def,CNF.eval_cons,Clause.eval_cons,Clause.eval_nil,Literal.eval,Bool.and_eq_true,
    Bool.or_false]
  rw [CNF.eval_eq_true_iff]
  simp only [List.forall_mem_map,Clause.eval_cons,Literal.eval,Bool.or_eq_true]
  tauto

theorem challenge_shared (f : CNF Nat) (a : Nat → Bool) :
    Shared (challenge f) a ↔ a (guardName f) = true ∧ (a (activation f) = true ∨ a (alternate f) = true) := by
  rw [shared_iff,first_panel,second_panel]
  tauto

theorem challenge_both_live (f : CNF Nat) (b : Bool) : (panel (challenge f) b).Satisfiable := by
  refine ⟨fun _ => true,?_⟩
  cases b
  · exact (first_panel ..).mpr ⟨rfl,rfl⟩
  · exact (second_panel ..).mpr ⟨rfl,rfl⟩

theorem challenge_baseline_live (f : CNF Nat) : (independent (challenge f)).Satisfiable :=
  ⟨fun _ => true,shared_sound ⟨false,(first_panel ..).mpr ⟨rfl,rfl⟩⟩⟩

theorem challenge_width {f : CNF Nat} (wide : ∀ r ∈ f, r.length ≤ 3) :
    ∀ g ∈ challenge f, g.1.length ≤ 1 ∧ g.2.length ≤ 4 := by
  intro g used
  simp only [challenge,challengeWith,List.mem_cons] at used
  rcases used with rfl | rfl | rfl | listed
  · simp
  · simp
  · simp
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp listed
    exact ⟨le_rfl,Nat.succ_le_succ (wide r hr)⟩

theorem sharing_unsafe_iff_sat (f : CNF Nat) : ¬ Safe (challenge f) ↔ f.Satisfiable := by
  constructor
  · intro failure
    by_contra no
    apply failure
    intro a
    refine ⟨fun good => (challenge_shared ..).mpr ?_,shared_sound⟩
    obtain ⟨y,h⟩ := (challenge_independent ..).mp good
    rcases h with z | w | model
    · exact ⟨y,Or.inl z⟩
    · exact ⟨y,Or.inr w⟩
    · exact (no ⟨a,model⟩).elim
  · rintro ⟨b,model⟩ safe
    let a := Function.update (Function.update (Function.update b (alternate f) false)
      (activation f) false) (guardName f) true
    have offZ : a (activation f) = false := by
      have diff : activation f ≠ guardName f := by simp [activation]
      simp [a,diff]
    have offW : a (alternate f) = false := by
      have left : alternate f ≠ guardName f := by simp [alternate]
      have right : alternate f ≠ activation f := by simp [alternate,activation]
      simp [a,left,right]
    have y : a (guardName f) = true := by simp [a]
    have agrees (r : Clause Nat) (hr : r ∈ f) (l : Literal Nat) (hl : l ∈ r) : a l.1 = b l.1 := by
      have within := WideGrid.opening_fresh (List.mem_flatten.mpr ⟨r,hr,hl⟩)
      have dy : l.1 ≠ guardName f := Nat.ne_of_lt within
      have dz : l.1 ≠ activation f := by unfold activation guardName; omega
      have dw : l.1 ≠ alternate f := by unfold alternate guardName; omega
      simp [a,dy,dz,dw]
    have kept := (formula_eval_eq agrees).trans model
    have pass := (challenge_independent ..).mpr ⟨y,Or.inr (Or.inr kept)⟩
    have fixed := (challenge_shared ..).mp ((safe a).mp pass)
    simp [offZ,offW] at fixed

def deny (r : Clause Nat) : CNF Nat :=
  r.map fun l => [(l.1,!l.2)]

def countercheck (base : CNF Nat) (left right : Clause Nat) : CNF Nat :=
  base ++ deny left ++ deny right

def counterchecks (gs : Groups) : List (CNF Nat) :=
  let base := independent gs
  let right := panel gs true
  (panel gs false).flatMap fun l => right.map (countercheck base l)

private theorem different_bool (a b : Bool) : a ≠ b ↔ a = !b := by
  cases a <;> cases b <;> decide

private theorem deny_exact (r : Clause Nat) (a : Nat → Bool) :
    (deny r).eval a = true ↔ ¬ r.eval a = true := by
  rw [CNF.eval_eq_true_iff,Clause.eval_eq_true_iff]
  simp only [deny,List.forall_mem_map,Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval,beq_iff_eq]
  constructor
  · rintro h ⟨l,hl,yes⟩
    exact ((different_bool (a l.1) l.2).mpr (h l hl)) yes
  · intro off l hl
    exact (different_bool ..).mp (fun yes => off ⟨l,hl,yes⟩)

private theorem failed_clause {f : CNF Nat} {a : Nat → Bool} (off : ¬ f.eval a = true) :
    ∃ r ∈ f, ¬ r.eval a = true := by
  by_contra no
  exact off ((CNF.eval_eq_true_iff ..).mpr (fun r hr => by
    by_contra bad
    exact no ⟨r,hr,bad⟩))

theorem counterchecks_exact (gs : Groups) :
    ¬ Safe gs ↔ ∃ f ∈ counterchecks gs, f.Satisfiable := by
  constructor
  · intro failure
    have counter : ∃ a : Nat → Bool, (independent gs).eval a = true ∧ ¬ Shared gs a := by
      by_contra none
      apply failure
      intro a
      refine ⟨fun yes => ?_,shared_sound⟩
      by_contra blocked
      exact none ⟨a,yes,blocked⟩
    obtain ⟨a,base,blocked⟩ := counter
    have missed : ¬((panel gs false).eval a = true ∨ (panel gs true).eval a = true) :=
      fun side => blocked ((shared_iff gs a).mpr side)
    obtain ⟨l,hl,left⟩ := failed_clause (not_or.mp missed).1
    obtain ⟨r,hr,right⟩ := failed_clause (not_or.mp missed).2
    refine ⟨countercheck (independent gs) l r,List.mem_flatMap.mpr ⟨l,hl,List.mem_map_of_mem hr⟩,a,?_⟩
    simp only [countercheck,CNF.eval_append,Bool.and_eq_true]
    exact ⟨⟨base,(deny_exact ..).mpr left⟩,(deny_exact ..).mpr right⟩
  · rintro ⟨f,used,a,evaluates⟩ safe
    obtain ⟨l,hl,list⟩ := List.mem_flatMap.mp used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp list
    simp only [countercheck,CNF.eval_append,Bool.and_eq_true] at evaluates
    rcases (shared_iff gs a).mp ((safe a).mp evaluates.1.1) with yes | yes
    · exact (deny_exact ..).mp evaluates.1.2 ((CNF.eval_eq_true_iff ..).mp yes l hl)
    · exact (deny_exact ..).mp evaluates.2 ((CNF.eval_eq_true_iff ..).mp yes r hr)

theorem counterchecks_length (gs : Groups) : (counterchecks gs).length = gs.length^2 := by
  simp [counterchecks,panel,List.length_flatMap,Function.comp_def,List.map_const',List.sum_replicate,pow_two]

def sharedHead (gs : Groups) : Clause Nat := (gs.headD ([],[])).1

def commonTest (gs : Groups) : Bool :=
  let head := sharedHead gs
  decide (head.length ≤ 2) &&
    gs.all (fun g => (g.1 == head) && decide (g.2.length ≤ 2))

def commonName (gs : Groups) : Nat := WideGrid.opening (sharedHead gs ++ (panel gs true).flatten)

def tryCommon (gs : Groups) : Option (Nat × CNF Nat) :=
  if commonTest gs then
    let x := commonName gs
    some (x,commonEncode x (sharedHead gs) (panel gs true))
  else none

private theorem commonTest_cases {gs : Groups} (hit : commonTest gs = true) :
    (sharedHead gs).length ≤ 2 ∧
      ∀ g ∈ gs, g.1 = sharedHead gs ∧ g.2.length ≤ 2 := by
  simpa [commonTest,Bool.and_eq_true,List.all_eq_true] using hit

private theorem same_layout {gs : Groups} (hit : commonTest gs = true) :
    common (sharedHead gs) (panel gs true) = gs := by
  simp only [common,panel,row,ite_true,List.map_map,Function.comp_def]
  conv_rhs => rw [← List.map_id gs]
  apply List.map_congr_left
  intro g hg
  exact Prod.ext ((commonTest_cases hit).2 g hg).1.symm rfl

theorem tryCommon_preserves {gs : Groups} {x : Nat} {f : CNF Nat}
    (out : tryCommon gs = some (x,f)) (a : Nat → Bool) :
    ExtendsBy f {x} a ↔ (independent gs).eval a = true := by
  by_cases hit : commonTest gs = true
  · simp only [tryCommon,hit,ite_true,Option.some.injEq,Prod.mk.injEq] at out
    obtain ⟨sameName,sameFormula⟩ := out
    subst x f
    have outside (l : Literal Nat) (hl : l ∈ sharedHead gs ++ (panel gs true).flatten) :
        l.1 ≠ commonName gs := Nat.ne_of_lt (WideGrid.opening_fresh hl)
    rw [commonEncode_exact _ _ _
      (fun l hl => outside l (List.mem_append_left _ hl))
      (fun r hr l hl => outside l (List.mem_append_right _
        (List.mem_flatten.mpr ⟨r,hr,hl⟩))),same_layout hit]
  · simp [tryCommon,hit] at out

theorem tryCommon_width_size {gs : Groups} {x : Nat} {f : CNF Nat}
    (out : tryCommon gs = some (x,f)) :
    (∀ r ∈ f, r.length ≤ 3) ∧ f.length = gs.length+1 := by
  by_cases hit : commonTest gs = true
  · simp only [tryCommon,hit,ite_true,Option.some.injEq,Prod.mk.injEq] at out
    obtain ⟨sameName,sameFormula⟩ := out
    subst x f
    obtain ⟨short,entries⟩ := commonTest_cases hit
    refine ⟨commonEncode_width short (fun r hr => ?_),by simp [commonEncode_size,panel]⟩
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    exact (entries g hg).2
  · simp [tryCommon,hit] at out

end BooleanWitnessAlgebra.Conditional.Syndrome.SharedChoice
