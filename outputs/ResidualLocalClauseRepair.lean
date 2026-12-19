import ResidualRetainedMatchingHardness
import ResidualProbeLinearSeedScheduleNative
import ResidualSemanticSupportFloodClosureNative

namespace CanonicalResidual.LocalClauseRepair

open Cslib.Logic.PL Cslib.Complexity
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open TwoTerminal (Names localRows mem_local)
open Std.Sat (Literal)

set_option maxRecDepth 6200
set_option maxHeartbeats 1050000

abbrev Job := CNF Nat × Clause Nat
abbrev Profiles := List (CNF Nat)

def negations (c : Clause Nat) : Clause Nat := c.map Literal.negate

def pinned (pins : Clause Nat) (a : Nat → Bool) : Prop :=
  ∀ l ∈ pins, a l.1 = l.2

def scope (r : Clause Nat) : Names := r.map Prod.fst

def nearby (q : Job) : CNF Nat := localRows q.1 (scope q.2)

def exteriorBinary (q : Job) : CNF Nat :=
  (TwoTerminal.outsideRows q.1 (scope q.2)).filter (fun r => decide (r.length ≤ 2))

def badPhase (q : Job) : CNF Nat :=
  (nearby q).restrictList (negations q.2) ++ exteriorBinary q

def phases (r : Clause Nat) : CNF Nat :=
  (Probe.SupportClosure.LinearSeeds.assignments (scope r)).filter
    (fun pins => r.any (fun l => pins.contains l))

def repairProfiles (q : Job) : Profiles :=
  ((phases q.2).map (nearby q).restrictList).dedup

def blocks (o : Oracle) : Nat → Profiles → Clause Nat → Bool
  | 0, ps, pins => ps.isEmpty && ProjectedPins.Shared.check o pins
  | _ + 1, [], pins => ProjectedPins.Shared.check o pins
  | n+1, p :: ps, pins =>
      p.any (fun row =>
        let more := (pins ++ negations row).dedup
        ProjectedPins.Shared.check o more && blocks o n ps more)

def misses (q : Job) : Bool :=
  let base := badPhase q
  blocks (build base) 8 (repairProfiles q) []

def accepts (q : Job) : Bool :=
  OneSAT.exactClauseCheck q.2 && q.1.all (fun r => decide (r.length ≤ 3)) && !misses q

def Repairable (q : Job) : Prop :=
  ∀ a : Nat → Bool, (nearby q).eval a = true → (exteriorBinary q).eval a = true →
    ∃ b : Nat → Bool, (nearby q).eval b = true ∧ q.2.eval b = true ∧
      ∀ v ∉ scope q.2, b v = a v

theorem negations_exact (r : Clause Nat) (a : Nat → Bool) :
    pinned (negations r) a ↔ r.eval a = false := by
  rw [Bool.eq_false_iff]
  change pinned (negations r) a ↔ ¬ r.eval a = true
  rw [not_congr (Clause.eval_eq_true_iff ..)]
  simp only [pinned,negations,List.forall_mem_map]
  constructor
  · rintro values ⟨l,hl,yes⟩
    have no := values l hl
    rcases l with ⟨v,b⟩
    change a v = !b at no
    cases b <;> simp_all
  · intro off l hl
    rcases l with ⟨v,b⟩
    change a v = !b
    cases b
    · exact Bool.eq_true_of_not_eq_false (fun same => off ⟨(v,false),hl,same⟩)
    · exact Bool.eq_false_of_not_eq_true (fun same => off ⟨(v,true),hl,same⟩)

private theorem failed_row {f : CNF Nat} {a : Nat → Bool} (no : f.eval a = false) :
    ∃ r ∈ f, r.eval a = false := by
  by_contra! all
  have yes := (CNF.eval_eq_true_iff ..).mpr (fun r hr => Bool.eq_true_of_not_eq_false (all r hr))
  exact Bool.false_ne_true (no.symm.trans yes)

theorem blocks_exact {base : CNF Nat} (thin : ∀ r ∈ base, r.length ≤ 2)
    {n : Nat} {ps : Profiles} (budget : ps.length ≤ n) (pins : Clause Nat) :
    blocks (build base) n ps pins = true ↔
      ∃ a : Nat → Bool, base.eval a = true ∧ pinned pins a ∧ ∀ g ∈ ps, g.eval a = false := by
  induction n generalizing ps pins with
  | zero =>
    cases ps with
    | nil => simpa [blocks,pinned] using GuardedPrivateEnvelope.pins_exact thin pins
    | cons p ps => simp at budget
  | succ n ih =>
    cases ps with
    | nil => simpa [blocks,pinned] using GuardedPrivateEnvelope.pins_exact thin pins
    | cons p ps =>
      have smaller : ps.length ≤ n := Nat.le_of_succ_le_succ budget
      simp only [blocks,List.any_eq_true,Bool.and_eq_true_iff]
      constructor
      · rintro ⟨row,inProfile,_,continues⟩
        obtain ⟨a,valid,forced,tail⟩ := (ih smaller _).mp continues
        have old : pinned pins a := fun l hl => forced l (List.mem_dedup.mpr (List.mem_append_left _ hl))
        have off : row.eval a = false := (negations_exact ..).mp
          (fun l hl => forced l (List.mem_dedup.mpr (List.mem_append_right _ hl)))
        refine ⟨a,valid,old,fun g hg => ?_⟩
        rcases List.mem_cons.mp hg with rfl | rest
        · exact Bool.eq_false_of_not_eq_true (fun yes =>
            Bool.false_ne_true (off.symm.trans ((CNF.eval_eq_true_iff ..).mp yes row inProfile)))
        · exact tail g rest
      · rintro ⟨a,valid,forced,all⟩
        obtain ⟨row,inProfile,off⟩ := failed_row (all p List.mem_cons_self)
        have more : pinned ((pins ++ negations row).dedup) a := by
          intro l hl
          rcases List.mem_append.mp (List.mem_dedup.mp hl) with old | new
          · exact forced l old
          · exact (negations_exact ..).mpr off l new
        exact ⟨row,inProfile,(GuardedPrivateEnvelope.pins_exact thin _).mpr ⟨a,valid,more⟩,
          (ih smaller _).mpr ⟨a,valid,more,fun g hg => all g (List.mem_cons_of_mem _ hg)⟩⟩

private theorem negations_scope (r : Clause Nat) : (negations r).map Prod.fst = scope r := by
  rw [scope,negations,List.map_map]
  exact List.map_congr_left (fun ⟨_,_⟩ _ => rfl)

theorem assignment_scope {r : Clause Nat} (three : r.length = 3) {p : Clause Nat}
    (used : p ∈ Probe.SupportClosure.LinearSeeds.assignments (scope r)) : p.map Prod.fst = scope r := by
  have size : (scope r).length = 3 := by simpa [scope] using three
  generalize scope r = ns at size used ⊢
  rcases ns with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩ <;> simp at size
  subst rest
  simp only [Probe.SupportClosure.LinearSeeds.assignments,List.mem_flatMap,List.mem_map] at used
  obtain ⟨a,_,b,_,c,_,rfl⟩ := used
  rfl

theorem contains_assignment {r : Clause Nat} (three : r.length = 3) (a : Nat → Bool) :
    (scope r).map (fun v => (v,a v)) ∈ Probe.SupportClosure.LinearSeeds.assignments (scope r) := by
  have size : (scope r).length = 3 := by simpa [scope] using three
  revert size
  generalize scope r = ns
  intro size
  rcases ns with _ | ⟨u,_ | ⟨v,_ | ⟨w,rest⟩⟩⟩ <;> simp at size
  subst rest
  exact List.mem_flatMap.mpr ⟨a u,by cases a u <;> decide,
    List.mem_flatMap.mpr ⟨a v,by cases a v <;> decide,List.mem_map.mpr ⟨a w,by cases a w <;> decide,rfl⟩⟩⟩

theorem applyAssignList_outside (p : Clause Nat) (a : Nat → Bool) (v : Nat)
    (away : v ∉ p.map Prod.fst) : CNF.applyAssignList p a v = a v := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    rw [List.map_cons,List.mem_cons,not_or] at away
    rw [CNF.applyAssignList_cons,Function.update_of_ne away.1,ih away.2]

private theorem applied_at_member {p : Clause Nat} {a b : Nat → Bool}
    (fixed : pinned p b) (v : Nat) (member : v ∈ p.map Prod.fst) :
    CNF.applyAssignList p a v = b v := by
  induction p with
  | nil => simp at member
  | cons l p ih =>
    rw [CNF.applyAssignList_cons]
    rcases List.mem_cons.mp member with equal | tail
    · change v = l.1 at equal
      subst v
      rw [Function.update_self]
      exact (fixed l List.mem_cons_self).symm
    · by_cases equal : v = l.1
      · subst v
        rw [Function.update_self]
        exact (fixed l List.mem_cons_self).symm
      · rw [Function.update_of_ne equal]
        exact ih (fun k hk => fixed k (List.mem_cons_of_mem _ hk)) tail

theorem applyAssignList_same {p : Clause Nat} {a b : Nat → Bool}
    (fixed : pinned p b) (agree : ∀ v ∉ p.map Prod.fst, a v = b v) :
    CNF.applyAssignList p a = b := by
  funext v
  by_cases member : v ∈ p.map Prod.fst
  · exact applied_at_member fixed v member
  · exact (applyAssignList_outside p a v member).trans (agree v member)

private theorem row_ancestor {f : CNF Nat} {pins : Clause Nat} {c : Clause Nat}
    (hc : c ∈ f.restrictList pins) : ∃ r ∈ f, c.Sublist r := by
  induction pins generalizing f with
  | nil => exact ⟨c,hc,List.Sublist.refl _⟩
  | cons l ps ih =>
    obtain ⟨r,hr,sub⟩ := ih hc
    obtain ⟨s,hs,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact ⟨s,hs,sub.trans List.filter_sublist⟩

theorem nearby_binary {q : Job} (short : ∀ r ∈ q.1, r.length ≤ 3) {p : Clause Nat}
    (covers : p.map Prod.fst = scope q.2) :
    ∀ r ∈ (nearby q).restrictList p, r.length ≤ 2 := by
  intro r hr
  obtain ⟨s,inNearby,sub⟩ := row_ancestor hr
  obtain ⟨inSource,l,inRow,inScope⟩ := mem_local.mp inNearby
  have proper : r ≠ s := by
    intro same
    have v : l.1 ∈ ((nearby q).restrictList p).vars :=
      CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa [same] using inRow⟩
    have apart := CNF.vars_restrictList_subset (nearby q) p (List.mem_toFinset.mpr v)
    exact (Finset.mem_sdiff.mp apart).2 (List.mem_toFinset.mpr (covers.symm ▸ inScope))
  have lt := Nat.lt_of_le_of_ne sub.length_le (fun equal => proper (sub.eq_of_length equal))
  have upper := short s inSource
  omega

theorem exteriorBinary_congr (q : Job) {a b : Nat → Bool} (same : ∀ v ∉ scope q.2, a v = b v) :
    (exteriorBinary q).eval a = (exteriorBinary q).eval b := by
  apply CNF.eval_congr
  intro v used
  obtain ⟨r,hr,polarity,hl⟩ := CNF.mem_vars.mp used
  exact same v ((TwoTerminal.mem_outside.mp (List.mem_filter.mp hr).1).2 (v,polarity) hl)

theorem badPhase_binary {q : Job} (short : ∀ r ∈ q.1, r.length ≤ 3) : ∀ r ∈ badPhase q, r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with inner | outer
  · exact nearby_binary short (negations_scope q.2) r inner
  · exact of_decide_eq_true (List.mem_filter.mp outer).2

theorem profiles_budget (q : Job) : (repairProfiles q).length ≤ 8 := by
  have smaller : (phases q.2).length ≤ 8 :=
    (List.length_filter_le ..).trans_eq (Probe.SupportClosure.LinearSeeds.assignments_count _)
  exact (List.dedup_sublist _).length_le.trans (by simpa [List.length_map] using smaller)

theorem profiles_exact {q : Job} (shape : q.2.IsExactThreeDistinct) (a : Nat → Bool) :
    (∃ g ∈ repairProfiles q, g.eval a = true) ↔
      ∃ b : Nat → Bool, (nearby q).eval b = true ∧ q.2.eval b = true ∧
        ∀ v ∉ scope q.2, b v = a v := by
  constructor
  · rintro ⟨g,used,model⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨seen,found⟩ := List.mem_filter.mp hp
    have same := assignment_scope shape.length_eq seen
    have unique : (p.map Prod.fst).Nodup := same.symm ▸ shape.nodup_map_fst
    obtain ⟨l,hl,bit⟩ := List.any_eq_true.mp found
    exact ⟨CNF.applyAssignList p a,(CNF.eval_restrictList ..).symm.trans model,
      (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,CNF.applyAssignList_eq_of_nodup unique a (List.contains_iff_mem.mp bit)⟩,
      fun v off => applyAssignList_outside p a v (same.symm ▸ off)⟩
  · rintro ⟨b,model,target,outside⟩
    let p := (scope q.2).map (fun v => (v,b v))
    have same : p.map Prod.fst = scope q.2 := by simp [p,List.map_map,Function.comp_def]
    have fixed : pinned p b := by
      intro l hl
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
      rfl
    have identical : CNF.applyAssignList p a = b :=
      applyAssignList_same fixed (fun v off => (outside v (same ▸ off)).symm)
    have hits : q.2.any (fun l => p.contains l) = true := by
      obtain ⟨l,hl,bit⟩ := (Clause.eval_eq_true_iff ..).mp target
      have used : l.1 ∈ scope q.2 := List.mem_map_of_mem (f := Prod.fst) hl
      have read : (l.1,b l.1) = l := by rw [bit,Prod.eta]
      exact List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr (read ▸ List.mem_map_of_mem used)⟩
    have used : p ∈ phases q.2 := List.mem_filter.mpr ⟨contains_assignment shape.length_eq b,hits⟩
    refine ⟨(nearby q).restrictList p,List.mem_dedup.mpr (List.mem_map_of_mem used),?_⟩
    simpa only [CNF.eval_restrictList,identical] using model

theorem misses_exact {q : Job} (short : ∀ r ∈ q.1, r.length ≤ 3) :
    misses q = true ↔ ∃ a : Nat → Bool, (badPhase q).eval a = true ∧
      ∀ g ∈ repairProfiles q, g.eval a = false := by
  simpa [misses,pinned] using blocks_exact (badPhase_binary short) (profiles_budget q) ([] : Clause Nat)

theorem no_obstruction_iff {q : Job} (shape : q.2.IsExactThreeDistinct) (short : ∀ r ∈ q.1, r.length ≤ 3) :
    misses q = false ↔ Repairable q := by
  constructor
  · intro none a model guards
    by_cases yes : q.2.eval a = true
    · exact ⟨a,model,yes,fun _ _ => rfl⟩
    · have off : q.2.eval a = false := Bool.eq_false_of_not_eq_true yes
      have same : CNF.applyAssignList (negations q.2) a = a :=
        applyAssignList_same ((negations_exact ..).mpr off) (fun _ _ => rfl)
      have base : (badPhase q).eval a = true := by
        simp only [badPhase,CNF.eval_append,CNF.eval_restrictList,same,model,guards,Bool.and_self]
      apply (profiles_exact shape a).mp
      by_contra! absent
      have all : ∀ g ∈ repairProfiles q, g.eval a = false := fun g used =>
        Bool.eq_false_of_not_eq_true (absent g used)
      exact Bool.false_ne_true (none.symm.trans ((misses_exact short).mpr ⟨a,base,all⟩))
  · intro fix
    apply Bool.eq_false_of_not_eq_true
    intro found
    obtain ⟨a,base,all⟩ := (misses_exact short).mp found
    let seed := CNF.applyAssignList (negations q.2) a
    have both : (nearby q).eval seed = true ∧ (exteriorBinary q).eval a = true := by
      simpa only [badPhase,CNF.eval_append,CNF.eval_restrictList,Bool.and_eq_true_iff,seed] using base
    have agrees (v : Nat) (out : v ∉ scope q.2) : seed v = a v :=
      applyAssignList_outside _ _ _ (negations_scope q.2 ▸ out)
    have guards := (exteriorBinary_congr q agrees).trans both.2
    obtain ⟨b,model,sat,away⟩ := fix seed both.1 guards
    have preserving : ∀ v ∉ scope q.2, b v = a v := fun v out =>
      (away v out).trans (agrees v out)
    obtain ⟨g,used,yes⟩ := (profiles_exact shape a).mpr ⟨b,model,sat,preserving⟩
    exact Bool.false_ne_true ((all g used).symm.trans yes)

theorem accepts_exact (q : Job) : accepts q = true ↔
    q.2.IsExactThreeDistinct ∧ (∀ r ∈ q.1, r.length ≤ 3) ∧ Repairable q := by
  have width : q.1.all (fun r => decide (r.length ≤ 3)) = true ↔ ∀ r ∈ q.1, r.length ≤ 3 := by
    simp [List.all_eq_true]
  simp only [accepts,Bool.and_eq_true_iff,OneSAT.exactClauseCheck_iff,width,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨shape,short⟩,free⟩
    exact ⟨shape,short,(no_obstruction_iff shape short).mp free⟩
  · rintro ⟨shape,short,repair⟩
    exact ⟨⟨shape,short⟩,(no_obstruction_iff shape short).mpr repair⟩

theorem repair_all {q : Job} (fix : Repairable q) {a : Nat → Bool} (model : q.1.eval a = true) :
    ∃ b : Nat → Bool, q.1.eval b = true ∧ q.2.eval b = true ∧
      ∀ v ∉ scope q.2, b v = a v := by
  have near : (nearby q).eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_local.mp hr).1)
  have guards : (exteriorBinary q).eval a = true := (CNF.eval_eq_true_iff ..).mpr
    (fun r hr => (CNF.eval_eq_true_iff ..).mp model r
      (TwoTerminal.mem_outside.mp (List.mem_filter.mp hr).1).1)
  obtain ⟨b,correct,target,away⟩ := fix a near guards
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,target,away⟩
  intro r hr
  by_cases touched : TwoTerminal.touches (scope q.2) r = true
  · exact (CNF.eval_eq_true_iff ..).mp correct r (List.mem_filter.mpr ⟨hr,touched⟩)
  · have outside : ∀ l ∈ r, l.1 ∉ scope q.2 := fun l hl used =>
      touched ((TwoTerminal.touches_iff ..).mpr ⟨l,hl,used⟩)
    exact (Clause.eval_congr (fun l hl => away l.1 (outside l hl))).trans
      ((CNF.eval_eq_true_iff ..).mp model r hr)

def without (f : CNF Nat) (r : Clause Nat) : CNF Nat := f.filter (· != r)

def pick (f : CNF Nat) : Option (Clause Nat) := f.find? (fun r => accepts (without f r,r))

def step (f : CNF Nat) : CNF Nat := (pick f).elim f (without f)

theorem without_sublist (f : CNF Nat) (r : Clause Nat) : (without f r).Sublist f := List.filter_sublist

theorem without_exact {f : CNF Nat} {r : Clause Nat}
    (cert : accepts (without f r,r) = true) : (without f r).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,valid,target,_⟩ := repair_all ((accepts_exact _).mp cert).2.2 model
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr (fun s hs => ?_)⟩
    by_cases same : s = r
    · exact same.symm ▸ target
    · exact (CNF.eval_eq_true_iff ..).mp valid s (List.mem_filter.mpr ⟨hs,by simp [same]⟩)
  · rintro ⟨a,model⟩
    exact ⟨a,(CNF.eval_eq_true_iff ..).mpr
      (fun s hs => (CNF.eval_eq_true_iff ..).mp model s ((without_sublist f r).subset hs))⟩

theorem step_exact (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases chosen : pick f with
  | none => simp [step,chosen]
  | some r =>
    rw [step,chosen,Option.elim_some]
    have passed := List.find?_some chosen
    exact without_exact passed

theorem step_sublist (f : CNF Nat) : (step f).Sublist f := by
  cases chosen : pick f with
  | none => simp [step,chosen]
  | some r => simpa [step,chosen] using without_sublist f r

theorem pick_descent {f : CNF Nat} {r : Clause Nat} (chosen : pick f = some r) :
    (step f).length < f.length := by
  have seen := List.mem_of_find?_eq_some chosen
  rw [step,chosen,Option.elim_some,without]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨r,seen,by simp⟩

def saturate (f : CNF Nat) : CNF Nat := step^[f.length] f

theorem iteration_sublist (f : CNF Nat) (n : Nat) : (step^[n] f).Sublist f := by
  induction n with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_sublist _).trans ih

theorem saturate_exact (f : CNF Nat) : (saturate f).Satisfiable ↔ f.Satisfiable := by
  have preserves (n : Nat) : (step^[n] f).Satisfiable ↔ f.Satisfiable := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (step_exact _).trans ih
  exact preserves f.length

theorem saturate_fixed (f : CNF Nat) : step (saturate f) = saturate f := by
  have stops (n : Nat) (g : CNF Nat) (fuel : g.length ≤ n) : step (step^[n] g) = step^[n] g := by
    induction n generalizing g with
    | zero =>
      have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fuel)
      simp [empty,step,pick]
    | succ n ih =>
      cases chosen : pick g with
      | none =>
        have fixed : step g = g := by simp [step,chosen]
        rwa [Function.iterate_fixed fixed]
      | some r =>
        have shorter := pick_descent chosen
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stops f.length f le_rfl

end CanonicalResidual.LocalClauseRepair
