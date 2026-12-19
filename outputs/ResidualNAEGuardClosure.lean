import ResidualNAEGuardQuotientNative

/-! Share directional NAE consequences between the guard variables before quotienting. -/
namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure

open Cslib.Logic.PL
open NAEMotif (Lit neg holds nae)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Rows)

set_option maxHeartbeats 1500000

abbrev Arc := Nat × Lit × Lit
abbrev Bank := List Arc
abbrev Reports := List (Nat × Rows)
abbrev Setup := CNF Nat × List Nat × Bank

def emit (e : Arc) : CNF Nat := nae (e.1,true) e.2.1 (neg e.2.2)

def materialize (b : Bank) : CNF Nat := b.flatMap emit

def catalog (f : CNF Nat) : Bank :=
  let ls := alternatives f
  f.distinctVars.flatMap fun g => ls.flatMap fun u => ls.map fun v => (g,u,v)

theorem catalog_count (f : CNF Nat) :
    (catalog f).length = f.distinctVars.length * (2 * f.distinctVars.length)^2 := by
  simp only [catalog,List.length_flatMap,List.length_map,List.map_const',List.sum_replicate,
    selectors_count,pow_two,Nat.nsmul_eq_mul,Nat.mul_assoc]

def setup (f : CNF Nat) : Setup := (f,f.distinctVars,catalog f)

def table (p : CNF Nat × Nat) : Rows := GuardImplicationTable.collect (GuardImplicationTable.graph (board p))

private theorem complemented_eval (a : Nat → Bool) (l : Lit) :
    l.eval (fun v => !a v) = !(l.eval a) := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : a v <;> simp [Literal.eval,h]

theorem path_entails {f : CNF Nat} {e : Arc}
    (route : GuardImplicationTable.path (table (f,e.1)) e.2.1 e.2.2 = true)
    {a : Nat → Bool} (model : f.eval a = true) :
    (emit e).eval a = true := by
  have reach := (GuardImplicationTable.path_exact (board (f,e.1)) e.2.1 e.2.2).mp route
  have normalized := normalize_board (p := (f,e.1)) model
  have step (src : e.2.1.eval (normalize e.1 a) = true) :
      e.2.2.eval (normalize e.1 a) = true := by
    exact beq_iff_eq.mpr (CNF.eval_of_reach normalized reach (beq_iff_eq.mp src))
  simp only [emit,NAEMotif.nae_eval,NAEMotif.neg_eval]
  change holds (a e.1 == true) (e.2.1.eval a) (!(e.2.2.eval a)) = true
  cases h : a e.1
  · cases hu : e.2.1.eval a <;> cases hv : e.2.2.eval a <;> simp_all [holds,normalize,complemented_eval]
  · cases hu : e.2.1.eval a <;> cases hv : e.2.2.eval a <;> simp_all [holds,normalize]

def reports (s : Setup) (l : Bank) : Reports :=
  let live := s.1 ++ materialize l
  s.2.1.map fun g => (g,table (live,g))

def fires (r : Nat × Rows) (e : Arc) : Bool :=
  (r.1 == e.1) && GuardImplicationTable.path r.2 e.2.1 e.2.2

def keep (rs : Reports) (l : Bank) (e : Arc) : Bool :=
  l.contains e || rs.any (fun r => fires r e)

def grow (s : Setup) (l : Bank) : Bank :=
  let rs := reports s l
  s.2.2.filter (keep rs l)

def rounds (s : Setup) (k : Nat) : Bank := (grow s)^[k] []

def closure (f : CNF Nat) : Bank := rounds (setup f) (catalog f).length

theorem grow_sublist (s : Setup) (l : Bank) : (grow s l).Sublist s.2.2 := List.filter_sublist

theorem rounds_sublist (s : Setup) (k : Nat) : (rounds s k).Sublist s.2.2 := by
  cases k with
  | zero => exact List.nil_sublist _
  | succ k =>
    rw [rounds,Function.iterate_succ_apply']
    exact grow_sublist _ _

theorem grow_retains {s : Setup} {l : Bank} (within : l ⊆ s.2.2) : l ⊆ grow s l := by
  intro e he
  exact List.mem_filter.mpr ⟨within he,by simp [keep,he]⟩

theorem rounds_increasing (s : Setup) {i j : Nat} (order : i ≤ j) : rounds s i ⊆ rounds s j := by
  induction order with
  | refl => exact List.Subset.refl _
  | @step j _ ih =>
    intro e he
    have hit := grow_retains (rounds_sublist s j).subset (ih he)
    simpa only [rounds,Function.iterate_succ_apply'] using hit

theorem grow_entails {s : Setup} {l : Bank} {a : Nat → Bool}
    (base : s.1.eval a = true) (prior : (materialize l).eval a = true) :
    (materialize (grow s l)).eval a = true := by
  rw [materialize,CNF.eval_flatMap_eq_true_iff]
  intro e inGrow
  have next := (List.mem_filter.mp inGrow).2
  rcases Bool.or_eq_true_iff.mp next with was | seen
  · exact (CNF.eval_flatMap_eq_true_iff ..).mp prior e (List.contains_iff_mem.mp was)
  · obtain ⟨r,hr,traced⟩ := List.any_eq_true.mp seen
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨guard,route⟩ := Bool.and_eq_true_iff.mp traced
    have atGuard : g = e.1 := beq_iff_eq.mp guard
    subst g
    have live : CNF.eval a (s.1 ++ materialize l) = true := by simp [CNF.eval_append,base,prior]
    exact path_entails route live

theorem rounds_entails {s : Setup} {a : Nat → Bool} (model : s.1.eval a = true) (k : Nat) :
    (materialize (rounds s k)).eval a = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rounds,Function.iterate_succ_apply']
    exact grow_entails model ih

theorem closure_entails {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (materialize (closure f)).eval a = true := rounds_entails (s := setup f) model _

private def Canonical (s : Setup) (l : Bank) : Prop :=
  ∃ test : Arc → Bool, l = s.2.2.filter test

private theorem canonical_grows {s : Setup} {l : Bank} (canonical : Canonical s l) :
    l.Sublist (grow s l) := by
  obtain ⟨test,eq⟩ := canonical
  have retrim : (grow s l).filter test = l := by
    unfold grow
    conv_rhs => rw [eq]
    rw [List.filter_filter]
    apply List.filter_congr
    intro e used
    cases flag : test e
    · simp
    · have inside : e ∈ l := eq.symm ▸ List.mem_filter.mpr ⟨used,flag⟩
      simp [keep,inside]
  have sub : ((grow s l).filter test).Sublist (grow s l) := List.filter_sublist
  simpa only [retrim] using sub

private theorem fixed_after (s : Setup) (k : Nat) (l : Bank) (canon : Canonical s l)
    (budget : s.2.2.length ≤ k + l.length) : grow s ((grow s)^[k] l) = (grow s)^[k] l := by
  induction k generalizing l with
  | zero =>
    change grow s l = l
    have up := canonical_grows canon
    have cap := (grow_sublist s l).length_le
    have lower := up.length_le
    exact (up.eq_of_length (by omega)).symm
  | succ k ih =>
    by_cases eq : grow s l = l
    · rw [Function.iterate_fixed eq,eq]
    · have step : l.length < (grow s l).length := by
        apply lt_of_le_of_ne (canonical_grows canon).length_le
        exact fun len => eq ((canonical_grows canon).eq_of_length len).symm
      rw [Function.iterate_succ_apply]
      exact ih (grow s l) ⟨keep (reports s l) l,rfl⟩ (by omega)

theorem closure_fixed (f : CNF Nat) : grow (setup f) (closure f) = closure f :=
  fixed_after (setup f) (catalog f).length [] ⟨fun _ => false,by simp⟩ (by simp [setup])

def augment (f : CNF Nat) : CNF Nat := f ++ materialize (closure f)

theorem augment_eval (f : CNF Nat) (a : Nat → Bool) : (augment f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,augment,CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.left,fun h => ⟨h,closure_entails h⟩⟩

end CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure
