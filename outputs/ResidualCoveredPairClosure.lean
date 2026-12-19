import ResidualCoveredPairProjection

namespace CanonicalResidual.PinSummary.ExteriorScope.CoveredPairClosure

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Projects)
open GuardComponents (Query)
open TwoNameComponentQuotient (Names)
open CoveredPhaseInterface (Footprint)

set_option maxHeartbeats 2700000
set_option maxRecDepth 16500

abbrev Ends := Nat × Nat
abbrev Move := Ends × CNF Nat

def pairs (f : CNF Nat) : List Ends :=
  f.distinctVars.flatMap fun v => (f.distinctVars.filter (fun w => decide (v < w))).map (v,·)

theorem pairs_mem {f : CNF Nat} {p : Ends} :
    p ∈ pairs f ↔ p.1 ∈ f.vars ∧ p.2 ∈ f.vars ∧ p.1 < p.2 := by
  rcases p with ⟨v,w⟩
  simp [pairs,List.mem_flatMap,List.mem_filter,CNF.mem_distinctVars]

def offer (q : Query) (p : Ends) : Option Move :=
  if q.2.contains p.1 || q.2.contains p.2 then none
  else (CoveredPairProjection.probe (q.1,p)).map (p,·)

def pick (q : Query) : Option Move := (pairs q.1).findSome? (offer q)

theorem picked {q : Query} {m : Move} (hit : pick q = some m) :
    m.1 ∈ pairs q.1 ∧ m.1.1 ∉ q.2 ∧ m.1.2 ∉ q.2 ∧
      CoveredPairProjection.Output (q.1,m.1) m.2 := by
  obtain ⟨_,p,_,order,h,_⟩ := List.findSome?_eq_some_iff.mp hit
  have used : p ∈ pairs q.1 := by rw [order]; simp
  unfold offer at h
  split at h
  · contradiction
  · rename_i outside
    obtain ⟨g,result,rfl⟩ := Option.map_eq_some_iff.mp h
    refine ⟨used,?_,?_,CoveredPairProjection.probe_exact result⟩
    · exact fun live => outside (by simp [live])
    · exact fun live => outside (by simp [live])

theorem pick_of_unique {q : Query} {p : Ends} {g : CNF Nat}
    (used : p ∈ pairs q.1) (left : p.1 ∉ q.2) (right : p.2 ∉ q.2)
    (unique : ∀ t ∈ pairs q.1,t.1 ∉ q.2 → t.2 ∉ q.2 → t = p)
    (found : CoveredPairProjection.probe (q.1,p) = some g) :
    pick q = some (p,g) := by
  have emitted : offer q p = some (p,g) := by simp [offer,left,right,found]
  cases h : pick q with
  | none =>
    have doubt := (List.findSome?_eq_none_iff.mp h) p used
    rw [emitted] at doubt
    contradiction
  | some m =>
    have same := unique m.1 (picked h).1 (picked h).2.1 (picked h).2.2.1
    obtain ⟨_,t,_,_,test,_⟩ := List.findSome?_eq_some_iff.mp h
    unfold offer at test
    split at test
    · contradiction
    · obtain ⟨f,ok,rfl⟩ := Option.map_eq_some_iff.mp test
      have names : t = p := same
      subst t
      rw [found] at ok
      exact congrArg (fun x => some (p,x)) (Option.some.inj ok).symm

def step (s : Names) (f : CNF Nat) : CNF Nat :=
  ((CoveredPhaseInterface.pick (f,s)).elim
    ((pick (f,s)).elim f Prod.snd) Prod.snd).dedup

private theorem dedup_eval (f : CNF Nat) (a : Nat → Bool) :
    CNF.eval a f.dedup = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [List.mem_dedup]

theorem step_projects (s : Names) (f : CNF Nat) (x : Nat → Bool) :
    Projects (step s f) s x ↔ Projects f s x := by
  cases old : CoveredPhaseInterface.pick (f,s) with
  | some p =>
    simpa only [step,CoveredPhaseInterface.step,old,Option.elim_some] using
      CoveredPhaseInterface.step_projects s f x
  | none =>
    cases h : pick (f,s) with
    | none => simp [step,old,h,Projects,dedup_eval]
    | some m =>
      obtain ⟨_,left,right,exact_,_,_⟩ := picked h
      simp only [step,old,h,Option.elim_none,Option.elim_some,Projects,dedup_eval,exact_]
      constructor
      · rintro ⟨a,⟨w,rest,model⟩,agrees⟩
        refine ⟨w,model,fun v hv => ?_⟩
        exact (rest v (fun eq => left (eq ▸ hv)) (fun eq => right (eq ▸ hv))).trans (agrees v hv)
      · rintro ⟨a,model,agrees⟩
        exact ⟨a,⟨a,fun _ _ _ => rfl,model⟩,agrees⟩

theorem step_footprint (s : Names) {f g : CNF Nat} (history : Footprint f g) :
    Footprint f (step s g) := by
  cases old : CoveredPhaseInterface.pick (g,s) with
  | some p =>
    simpa only [step,CoveredPhaseInterface.step,old,Option.elim_some] using
      CoveredPhaseInterface.step_footprint s history
  | none =>
    cases h : pick (g,s) with
    | none => simpa [step,old,h,List.dedup_eq_self.mpr history.1] using history
    | some m =>
      have exact_ := (picked h).2.2.2
      simp only [step,old,h,Option.elim_none,Option.elim_some]
      refine ⟨List.nodup_dedup _,?_,?_⟩
      · intro l hl
        have seen := (CoveredPhaseInterface.footprint_dedup m.2).2.1 hl
        exact history.2.1 ((exact_.2.1 l seen).1)
      · intro r hr
        exact (exact_.2.2 r (List.mem_dedup.mp hr)).elim
          (fun source => history.2.2 r (List.mem_filter.mp source).1) Or.inr

theorem step_pair_decreases_two {s : Names} {f : CNF Nat} {m : Move}
    (old : CoveredPhaseInterface.pick (f,s) = none) (hit : pick (f,s) = some m) :
    (step s f).distinctVars.length + 2 ≤ f.distinctVars.length := by
  obtain ⟨found,_,_,_,labels,_⟩ := picked hit
  obtain ⟨left,right,order⟩ := pairs_mem.mp found
  have sub : (step s f).vars.toFinset ⊆ ((f.vars.toFinset.erase m.1.1).erase m.1.2) := by
    intro v hv
    have present : v ∈ CNF.vars m.2.dedup := by
      simpa only [step,old,hit,Option.elim_none,Option.elim_some] using List.mem_toFinset.mp hv
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp present
    obtain ⟨prior,off1,off2⟩ := labels (v,b) (List.mem_flatten.mpr ⟨r,List.mem_dedup.mp hr,hl⟩)
    obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp prior
    exact Finset.mem_erase.mpr ⟨off2,Finset.mem_erase.mpr
      ⟨off1,List.mem_toFinset.mpr (CNF.mem_vars.mpr ⟨c,hc,b,hl⟩)⟩⟩
  have bound := Finset.card_le_card sub
  have right' : m.1.2 ∈ f.vars.toFinset.erase m.1.1 := Finset.mem_erase.mpr
    ⟨Nat.ne_of_gt order,List.mem_toFinset.mpr right⟩
  have h1 := Finset.card_erase_add_one right'
  have h2 := Finset.card_erase_add_one (List.mem_toFinset.mpr left : m.1.1 ∈ f.vars.toFinset)
  rw [CNF.length_distinctVars,CNF.length_distinctVars]
  change (step s f).vars.toFinset.card + 2 ≤ f.vars.toFinset.card
  omega

theorem step_single_decreases {s : Names} {f : CNF Nat} {m : CoveredPhaseInterface.Move}
    (h : CoveredPhaseInterface.pick (f,s) = some m) :
    (step s f).distinctVars.length < f.distinctVars.length := by
  simpa only [step,CoveredPhaseInterface.step,h,Option.elim_some] using CoveredPhaseInterface.step_decreases h

private theorem fixed_after (s : Names) (n : Nat) (f : CNF Nat) (simple : f.Nodup)
    (enough : f.distinctVars.length ≤ n) :
    let g := (step s)^[n] f
    CoveredPhaseInterface.pick (g,s) = none ∧ pick (g,s) = none := by
  induction n generalizing f with
  | zero =>
    change CoveredPhaseInterface.pick (f,s) = none ∧ pick (f,s) = none
    cases old : CoveredPhaseInterface.pick (f,s) with
    | some m => have := step_single_decreases old; omega
    | none =>
      cases h : pick (f,s) with
      | none => simp
      | some m => have := step_pair_decreases_two old h; omega
  | succ n ih =>
    change CoveredPhaseInterface.pick ((step s)^[n+1] f,s) = none ∧ pick ((step s)^[n+1] f,s) = none
    have nextSimple : (step s f).Nodup := List.nodup_dedup _
    cases old : CoveredPhaseInterface.pick (f,s) with
    | some m =>
      rw [Function.iterate_succ_apply]
      exact ih _ nextSimple (by have := step_single_decreases old; omega)
    | none =>
      cases h : pick (f,s) with
      | some m =>
        rw [Function.iterate_succ_apply]
        exact ih _ nextSimple (by have := step_pair_decreases_two old h; omega)
      | none =>
        have fixed : step s f = f := by simp [step,old,h,List.dedup_eq_self.mpr simple]
        rw [Function.iterate_fixed fixed]
        simp [old,h]

def close (q : Query) : CNF Nat := (step q.2)^[q.1.distinctVars.length] q.1.dedup

theorem close_fixed (q : Query) :
    CoveredPhaseInterface.pick (close q,q.2) = none ∧ pick (close q,q.2) = none := by
  apply fixed_after q.2 _ _ (List.nodup_dedup _)
  apply (CNF.nodup_distinctVars _).length_le_of_subset
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,List.mem_dedup.mp hr,b,hl⟩)

theorem close_projects (q : Query) (x : Nat → Bool) :
    Projects (close q) q.2 x ↔ Projects q.1 q.2 x := by
  unfold close
  generalize q.1.distinctVars.length = n
  induction n with
  | zero => simp [Projects,dedup_eval]
  | succ n ih => rw [Function.iterate_succ_apply',step_projects,ih]

theorem close_sat (q : Query) : (close q).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,good,_⟩ := (close_projects q a).mp ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,good⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,good,_⟩ := (close_projects q a).mpr ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,good⟩

theorem binary_after_first {q : Query} (one : 0 < q.1.distinctVars.length)
    (binary : ∀ r ∈ step q.2 q.1.dedup,r.length ≤ 2) : ∀ r ∈ close q,r.length ≤ 2 := by
  have preserved (f : CNF Nat) (simple : f.Nodup) (thin : ∀ r ∈ f,r.length ≤ 2) (n : Nat) :
      ∀ r ∈ (step q.2)^[n] f,r.length ≤ 2 := by
    induction n with
    | zero => exact thin
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hist := step_footprint q.2 (f := (step q.2)^[n] f) (g := (step q.2)^[n] f) ?_
      · exact fun r hr => (hist.2.2 r hr).elim (ih r) id
      · refine ⟨?_,fun _ hv => hv,fun _ hr => Or.inl hr⟩
        cases n with
        | zero => exact simple
        | succ n => rw [Function.iterate_succ_apply']; exact List.nodup_dedup _
  unfold close
  generalize h : q.1.distinctVars.length = n at *
  cases n with
  | zero => omega
  | succ n =>
    rw [Function.iterate_succ_apply]
    exact preserved _ (List.nodup_dedup _) binary n

def prepare (cap : Nat) (q : Query) : Option (CNF Nat) := CoveredPhaseInterface.finish cap (close q,q.2)

def pinnedExcept (f : CNF Nat) (p : Ends) : Names :=
  f.distinctVars.filter (fun v => !(v == p.1 || v == p.2))

def candidates (f : CNF Nat) : List Names :=
  CoveredPhaseInterface.candidates f ++ (pairs f).map (pinnedExcept f)

theorem pins_except_mem {f : CNF Nat} {p : Ends} (used : p ∈ pairs f) :
    pinnedExcept f p ∈ candidates f := List.mem_append_right _ (List.mem_map_of_mem used)

def locate (cap : Nat) (f : CNF Nat) : Option (CNF Nat) :=
  (candidates f).findSome? (fun s => prepare cap (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  ((locate cap f).map TwoSAT.solve).orElse (fun _ => CoveredPhaseInterface.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem prepare_exact {cap : Nat} {q : Query} {g : CNF Nat} (hit : prepare cap q = some g) :
    TwoSAT.solve g = true ↔ q.1.Satisfiable := by
  have out : (∀ r ∈ g,r.length ≤ 2) ∧ (g.Satisfiable ↔ (close q).Satisfiable) := by
    change (if CoveredPhaseInterface.narrow (close q) then some (close q) else
      PrivatePivotBinaryInterface.prepare cap (close q,q.2)) = some g at hit
    split at hit
    · rename_i small
      obtain rfl := (Option.some.inj hit).symm
      exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp small r hr),Iff.rfl⟩
    · exact PrivatePivotBinaryInterface.prepare_exact hit
  exact ((TwoSAT.solve_eq_true_iff_mem g).trans (and_iff_right out.1)).trans
    (out.2.trans (close_sat q))

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate cap f with
  | none => exact CoveredPhaseInterface.solve_with_exact (by simpa [solveWith,h] using hit)
  | some g =>
    obtain ⟨_,s,_,_,ran,_⟩ := List.findSome?_eq_some_iff.mp h
    have eq : TwoSAT.solve g = b := by simpa [solveWith,h] using hit
    exact eq ▸ prepare_exact ran

theorem solve_with_admits {cap : Nat} {f : CNF Nat} {s : Names} {g : CNF Nat}
    (candidate : s ∈ candidates f) (found : prepare cap (f,s) = some g) :
    solveWith cap f = some (TwoSAT.solve g) := by
  cases h : locate cap f with
  | none =>
    have bad := (List.findSome?_eq_none_iff.mp h) s candidate
    rw [found] at bad
    contradiction
  | some g' =>
    obtain ⟨_,t,_,_,ran,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((prepare_exact ran).trans (prepare_exact found).symm)
    simp [solveWith,h,same]

theorem extends_single {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : CoveredPhaseInterface.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate cap f with
  | none => simpa [solveWith,h] using hit
  | some g =>
    obtain ⟨_,s,_,_,ran,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((prepare_exact ran).trans
      (CoveredPhaseInterface.solve_with_exact hit).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.CoveredPairClosure
