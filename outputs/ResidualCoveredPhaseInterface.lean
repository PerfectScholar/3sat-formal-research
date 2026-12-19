import ResidualPrivatePivotBinaryInterface
import ResidualBinaryCoverProfileNative

namespace CanonicalResidual.PinSummary.ExteriorScope.CoveredPhaseInterface

open Cslib.Logic.PL Cslib.Complexity
open GuardedCoreProjection (Projects)
open GuardComponents (Query)
open TwoNameComponentQuotient (Names)
open BoundedPivot (Input phase outsideRows)

set_option maxHeartbeats 2600000
set_option maxRecDepth 17000

def coveredBy (strong weak : CNF Nat) : Bool :=
  weak.all fun r => strong.any fun c => c.all r.contains

theorem coveredBy_sound {strong weak : CNF Nat} (hit : coveredBy strong weak = true)
    {a : Nat → Bool} (model : strong.eval a = true) : weak.eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨c,hc,inside⟩ := List.any_eq_true.mp (List.all_eq_true.mp hit r hr)
  obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model c hc)
  exact (Clause.eval_eq_true_iff ..).mpr
    ⟨l,List.contains_iff_mem.mp (List.all_eq_true.mp inside l hl),ok⟩

theorem coveredBy_self (f : CNF Nat) : coveredBy f f = true := by
  apply List.all_eq_true.mpr
  intro r hr
  exact List.any_eq_true.mpr ⟨r,hr,List.all_eq_true.mpr (fun l hl => List.contains_iff_mem.mpr hl)⟩

def narrow (f : CNF Nat) : Bool := f.all fun r => decide (r.length ≤ 2)

def keep (weak strong : CNF Nat) : Bool := narrow weak && coveredBy strong weak

def chooseArm (p : CNF Nat × CNF Nat) : Option (CNF Nat) :=
  if keep p.1 p.2 then some p.1 else if keep p.2 p.1 then some p.2 else none

theorem choose_exact {p : CNF Nat × CNF Nat} {g : CNF Nat} (hit : chooseArm p = some g) :
    (g = p.1 ∨ g = p.2) ∧ (∀ r ∈ g,r.length ≤ 2) ∧
      ∀ a : Nat → Bool, g.eval a = true ↔ p.1.eval a = true ∨ p.2.eval a = true := by
  have facts {f h : CNF Nat} (held : keep f h = true) :
      (∀ r ∈ f,r.length ≤ 2) ∧ ∀ a : Nat → Bool, h.eval a = true → f.eval a = true := by
    have both : narrow f = true ∧ coveredBy h f = true := by simpa only [keep,Bool.and_eq_true] using held
    exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp both.1 r hr),
      fun _ yes => coveredBy_sound both.2 yes⟩
  unfold chooseArm at hit
  split at hit
  · rename_i left
    obtain rfl := (Option.some.inj hit).symm
    exact ⟨Or.inl rfl,(facts left).1,fun a => ⟨Or.inl,fun h => h.elim id ((facts left).2 a)⟩⟩
  · split at hit
    · rename_i right
      obtain rfl := (Option.some.inj hit).symm
      exact ⟨Or.inr rfl,(facts right).1,fun a => ⟨Or.inr,fun h => h.elim ((facts right).2 a) id⟩⟩
    · contradiction

def fast (p : Input) : Option (CNF Nat) :=
  (chooseArm (phase p false,phase p true)).map (fun g => outsideRows p ++ g)

theorem fast_same {p : Input} (same : phase p false = phase p true) (thin : narrow (phase p false) = true) :
    fast p = some (outsideRows p ++ phase p false) := by
  simp [fast,chooseArm,keep,← same,thin,coveredBy_self]

def semantic (p : Input) : Option (CNF Nat) :=
  (BinaryCoverProfile.summary p).map (ContextualBinaryPivot.output p)

def probe (p : Input) : Option (CNF Nat) := (fast p).orElse (fun _ => semantic p)

private theorem in_phase {p : Input} {b : Bool} {l : Literal Nat} (seen : l ∈ (phase p b).flatten) :
    l ∈ p.1.flatten ∧ l.1 ≠ p.2 := by
  obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp seen
  obtain ⟨c,hc,_,hc'⟩ := CNF.mem_restrict.mp hr
  have prior : l ∈ c := by
    have old := hl
    rw [← hc'] at old
    exact (List.mem_filter.mp old).1
  have live : l.1 ∈ (phase p b).vars := CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩
  refine ⟨List.mem_flatten.mpr ⟨c,(List.mem_filter.mp hc).1,prior⟩,?_⟩
  intro eq
  rw [eq] at live
  exact CNF.notMem_vars_restrict (BoundedPivot.localRows p) p.2 b live

def Projection (p : Input) (g : CNF Nat) : Prop :=
  (∀ a : Nat → Bool, g.eval a = true ↔ ∃ b : Bool,p.1.eval (Function.update a p.2 b) = true) ∧
  (∀ l ∈ g.flatten,l ∈ p.1.flatten ∧ l.1 ≠ p.2) ∧
  (∀ r ∈ g,r ∈ p.1 ∨ r.length ≤ 2)

theorem fast_exact {p : Input} {g : CNF Nat} (hit : fast p = some g) : Projection p g := by
  obtain ⟨f,picked,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨phase_,thin,exact_⟩ := choose_exact picked
  refine ⟨?_,?_,?_⟩
  · intro a
    rw [← BoundedPivot.output_exact p a]
    simp only [BoundedPivot.output,CNF.eval_append,Bool.and_eq_true,BoundedPivot.summary_eval,exact_]
    rw [Bool.exists_bool]
    simp only [phase,CNF.eval_restrict]
  · intro l hl
    rw [List.flatten_append,List.mem_append] at hl
    rcases hl with old | new
    · obtain ⟨r,hr,used⟩ := List.mem_flatten.mp old
      refine ⟨List.mem_flatten.mpr ⟨r,(List.mem_filter.mp hr).1,used⟩,fun eq => ?_⟩
      exact BoundedPivot.outside_notMem p (eq ▸ CNF.mem_vars.mpr ⟨r,hr,l.2,used⟩)
    · rcases phase_ with same | same
      · exact in_phase (same ▸ new)
      · exact in_phase (same ▸ new)
  · intro r hr
    exact (List.mem_append.mp hr).elim (fun old => Or.inl (List.mem_filter.mp old).1)
      (fun new => Or.inr (thin r new))

theorem semantic_exact {p : Input} {g : CNF Nat} (hit : semantic p = some g) : Projection p g := by
  obtain ⟨f,known,rfl⟩ := Option.map_eq_some_iff.mp hit
  rw [BinaryCoverProfile.summary_eq] at known
  exact ⟨ContextualBinaryPivot.output_exact known,
    fun _ => ContextualBinaryPivot.output_literals known,fun r hr =>
      (List.mem_append.mp hr).elim (fun old => Or.inl (List.mem_filter.mp (List.mem_filter.mp old).1).1)
        (fun new => Or.inr (ContextualBinaryPivot.summary_shape known r new))⟩

theorem probe_exact {p : Input} {g : CNF Nat} (hit : probe p = some g) : Projection p g := by
  cases f : fast p with
  | none => exact semantic_exact (by simpa [probe,f] using hit)
  | some h => exact fast_exact (by simpa [probe,f] using hit)

theorem probe_complete {p : Input} (wide : ∀ r ∈ p.1,r.length ≤ 3)
    {g : CNF Nat} (thin : ∀ r ∈ g,r.length ≤ 2)
    (exact_ : ∀ a : Nat → Bool, g.eval a = true ↔
      (ContextualBinaryPivot.frame p).eval a = true ∧ ∃ b : Bool,(phase p b).eval a = true) :
    (probe p).isSome = true := by
  have yes := (ContextualBinaryPivot.summary_complete wide).mpr ⟨g,thin,exact_⟩
  cases h : ContextualBinaryPivot.summary p with
  | none => simp [h] at yes
  | some f => cases b : fast p <;> simp [probe,b,semantic,BinaryCoverProfile.summary_eq,h]

abbrev Move := Nat × CNF Nat

def offer (q : Query) (v : Nat) : Option Move :=
  if q.2.contains v then none else (probe (q.1,v)).map (v,·)

def pick (q : Query) : Option Move := q.1.distinctVars.findSome? (offer q)

def step (s : Names) (f : CNF Nat) : CNF Nat :=
  ((pick (f,s)).elim f Prod.snd).dedup

private theorem picked {q : Query} {p : Move} (hit : pick q = some p) :
    p.1 ∈ q.1.vars ∧ p.1 ∉ q.2 ∧ Projection (q.1,p.1) p.2 := by
  obtain ⟨_,v,_,order,test,_⟩ := List.findSome?_eq_some_iff.mp hit
  have used : v ∈ q.1.vars := CNF.mem_distinctVars.mp (by rw [order]; simp)
  unfold offer at test
  split at test
  · contradiction
  · rename_i off
    obtain ⟨g,hg,rfl⟩ := Option.map_eq_some_iff.mp test
    exact ⟨used,fun hv => off (List.contains_iff_mem.mpr hv),probe_exact hg⟩

private theorem eval_dedup (f : CNF Nat) (a : Nat → Bool) :
    CNF.eval a f.dedup = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [List.mem_dedup]

theorem step_projects (s : Names) (f : CNF Nat) (x : Nat → Bool) :
    Projects (step s f) s x ↔ Projects f s x := by
  unfold step
  simp only [Projects,eval_dedup]
  cases h : pick (f,s) with
  | none => rfl
  | some p =>
    obtain ⟨_,off,equiv,_,_⟩ := picked h
    simp only [Option.elim_some,equiv]
    constructor
    · rintro ⟨a,⟨b,model⟩,agrees⟩
      refine ⟨Function.update a p.1 b,model,fun v hv => ?_⟩
      have apart : v ≠ p.1 := by intro eq; subst v; exact off hv
      rw [Function.update_of_ne apart]
      exact agrees v hv
    · rintro ⟨a,model,agrees⟩
      exact ⟨a,⟨a p.1,by rwa [Function.update_eq_self]⟩,agrees⟩

def Footprint (original current : CNF Nat) : Prop :=
  current.Nodup ∧ current.flatten ⊆ original.flatten ∧
    ∀ r ∈ current,r ∈ original ∨ r.length ≤ 2

theorem footprint_dedup (f : CNF Nat) : Footprint f f.dedup :=
  ⟨List.nodup_dedup _,fun _ h => by
    obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp h
    exact List.mem_flatten.mpr ⟨r,List.mem_dedup.mp hr,hl⟩,
    fun _ hr => Or.inl (List.mem_dedup.mp hr)⟩

theorem step_footprint (s : Names) {f g : CNF Nat} (history : Footprint f g) :
    Footprint f (step s g) := by
  cases h : pick (g,s) with
  | none => simpa [step,h,List.dedup_eq_self.mpr history.1] using history
  | some p =>
    have marks := (picked h).2.2.2
    rw [step,h,Option.elim_some]
    refine ⟨List.nodup_dedup _,?_,?_⟩
    · intro l hl
      obtain ⟨r,hr,hl⟩ := List.mem_flatten.mp hl
      exact history.2.1 (marks.1 l (List.mem_flatten.mpr ⟨r,List.mem_dedup.mp hr,hl⟩)).1
    · intro r hr
      exact (marks.2 r (List.mem_dedup.mp hr)).elim (history.2.2 r) Or.inr

private theorem vars_of_labels {f g : CNF Nat} (labels : g.flatten ⊆ f.flatten) : g.vars ⊆ f.vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp (labels (List.mem_flatten.mpr ⟨r,hr,hl⟩))
  exact CNF.mem_vars.mpr ⟨c,hc,b,hl⟩

theorem step_decreases {s : Names} {f : CNF Nat} {p : Move} (hit : pick (f,s) = some p) :
    (step s f).distinctVars.length < f.distinctVars.length := by
  obtain ⟨used,_,_,labels,_⟩ := picked hit
  have sub : (step s f).flatten ⊆ p.2.flatten := by
    simpa [step,hit] using (footprint_dedup p.2).2.1
  have vars := vars_of_labels (fun l h => (labels l (sub h)).1)
  rw [CNF.length_distinctVars,CNF.length_distinctVars]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨fun v hv => List.mem_toFinset.mpr (vars (List.mem_toFinset.mp hv)),?_⟩
  intro eq
  have still : p.1 ∈ (step s f).vars := List.mem_toFinset.mp (eq.symm ▸ List.mem_toFinset.mpr used)
  obtain ⟨r,hr,b,seen⟩ := CNF.mem_vars.mp still
  exact (labels _ (sub (List.mem_flatten.mpr ⟨r,hr,seen⟩))).2 rfl

private theorem fixed_after (s : Names) (n : Nat) (f : CNF Nat) (simple : f.Nodup)
    (enough : f.distinctVars.length ≤ n) : pick ((step s)^[n] f,s) = none := by
  induction n generalizing f with
  | zero =>
    cases h : pick (f,s) with
    | none => exact h
    | some p => have := step_decreases h; omega
  | succ n ih =>
    cases h : pick (f,s) with
    | none =>
      have fixed : step s f = f := by simp [step,h,List.dedup_eq_self.mpr simple]
      exact (congrArg (fun g => pick (g,s)) (Function.iterate_fixed fixed (n+1))).trans h
    | some p =>
      rw [Function.iterate_succ_apply]
      have kept : (step s f).Nodup := List.nodup_dedup _
      have smaller := step_decreases h
      exact ih _ kept (by omega)

def close (q : Query) : CNF Nat := (step q.2)^[q.1.distinctVars.length] q.1.dedup

theorem close_fixed (q : Query) : pick (close q,q.2) = none := by
  apply fixed_after q.2 _ _ (List.nodup_dedup _)
  have incl := vars_of_labels (footprint_dedup q.1).2.1
  exact (CNF.nodup_distinctVars _).length_le_of_subset
    (fun v hv => CNF.mem_distinctVars.mpr (incl (CNF.mem_distinctVars.mp hv)))

theorem close_projects (q : Query) (x : Nat → Bool) :
    Projects (close q) q.2 x ↔ Projects q.1 q.2 x := by
  unfold close
  generalize q.1.distinctVars.length = n
  induction n with
  | zero => simp [Projects,eval_dedup]
  | succ n ih => rw [Function.iterate_succ_apply',step_projects,ih]

theorem close_sat (q : Query) : (close q).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,good,_⟩ := (close_projects q a).mp ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,good⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,good,_⟩ := (close_projects q a).mpr ⟨a,model,fun _ _ => rfl⟩
    exact ⟨b,good⟩

theorem close_single_private {f : CNF Nat} {s : Names} {v : Nat} {g : CNF Nat}
    (simple : f.Nodup) (used : v ∈ f.vars) (off : v ∉ s)
    (unique : ∀ w ∈ f.vars,w ≠ v → w ∈ s) (hit : probe (f,v) = some g) :
    close (f,s) = g.dedup := by
  have atPivot : offer (f,s) v = some (v,g) := by simp [offer,off,hit]
  have chosen : pick (f,s) = some (v,g) := by
    cases h : pick (f,s) with
    | none =>
      have bad := (List.findSome?_eq_none_iff.mp h) v (CNF.mem_distinctVars.mpr used)
      rw [atPivot] at bad
      contradiction
    | some p =>
      obtain ⟨_,w,_,order,verdict,_⟩ := List.findSome?_eq_some_iff.mp h
      have wUsed : w ∈ f.vars := CNF.mem_distinctVars.mp (by rw [order]; simp)
      by_cases same : w = v
      · subst w
        exact verdict.symm.trans atPivot
      · have blocked := unique w wUsed same
        simp [offer,blocked] at verdict
  have next : step s f = g.dedup := by simp [step,chosen]
  have shape := (probe_exact hit).2.1
  have stop : pick (g.dedup,s) = none := by
    cases h : pick (g.dedup,s) with
    | none => rfl
    | some p =>
      obtain ⟨live,notPinned,_⟩ := picked h
      obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
      obtain ⟨original,apart⟩ := shape _ (List.mem_flatten.mpr ⟨r,List.mem_dedup.mp hr,hl⟩)
      obtain ⟨c,hc,hl⟩ := List.mem_flatten.mp original
      exact (notPinned (unique _ (CNF.mem_vars.mpr ⟨c,hc,b,hl⟩) apart)).elim
  have fixed : step s g.dedup = g.dedup := by simp [step,stop,List.dedup_idem]
  have pos : 0 < f.distinctVars.length := List.length_pos_of_mem (CNF.mem_distinctVars.mpr used)
  rw [close, List.dedup_eq_self.mpr simple]
  cases h : f.distinctVars.length with
  | zero => omega
  | succ n => rw [Function.iterate_succ_apply,next,Function.iterate_fixed fixed]

def finish (cap : Nat) (q : Query) : Option (CNF Nat) :=
  if narrow q.1 then some q.1 else PrivatePivotBinaryInterface.prepare cap q

def prepare (cap : Nat) (q : Query) : Option (CNF Nat) := finish cap (close q,q.2)

def pinnedExcept (f : CNF Nat) (v : Nat) : Names := f.distinctVars.filter (· != v)

def candidates (f : CNF Nat) : List Names :=
  BinaryComponentInterface.candidates f ++ f.distinctVars.map (pinnedExcept f)

theorem pins_except_mem {f : CNF Nat} {v : Nat} (used : v ∈ f.vars) :
    pinnedExcept f v ∈ candidates f :=
  List.mem_append_right _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr used))

def locate (cap : Nat) (f : CNF Nat) : Option (CNF Nat) :=
  (candidates f).findSome? (fun s => prepare cap (f,s))

def solveWith (cap : Nat) (f : CNF Nat) : Option Bool :=
  ((locate cap f).map TwoSAT.solve).orElse (fun _ => PrivatePivotBinaryInterface.solveWith cap f)

def solve (f : CNF Nat) : Option Bool := solveWith (CheckedBinaryInterface.budget f) f

theorem prepare_exact {cap : Nat} {q : Query} {g : CNF Nat} (hit : prepare cap q = some g) :
    TwoSAT.solve g = true ↔ q.1.Satisfiable := by
  have spectrum : (∀ r ∈ g,r.length ≤ 2) ∧ (g.Satisfiable ↔ (close q).Satisfiable) := by
    change (if narrow (close q) then some (close q) else
      PrivatePivotBinaryInterface.prepare cap (close q,q.2)) = some g at hit
    split at hit
    · rename_i small
      obtain rfl := (Option.some.inj hit).symm
      exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp small r hr),Iff.rfl⟩
    · exact PrivatePivotBinaryInterface.prepare_exact hit
  exact ((TwoSAT.solve_eq_true_iff_mem g).trans (and_iff_right spectrum.1)).trans
    (spectrum.2.trans (close_sat q))

theorem solve_with_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveWith cap f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : locate cap f with
  | none => exact PrivatePivotBinaryInterface.solve_with_exact (by simpa [solveWith,h] using hit)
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

theorem extends_private {cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : PrivatePivotBinaryInterface.solveWith cap f = some b) : solveWith cap f = some b := by
  cases h : locate cap f with
  | none => simpa [solveWith,h] using hit
  | some g =>
    obtain ⟨_,s,_,_,ran,_⟩ := List.findSome?_eq_some_iff.mp h
    have same := Bool.eq_iff_iff.mpr ((prepare_exact ran).trans
      (PrivatePivotBinaryInterface.solve_with_exact hit).symm)
    simp [solveWith,h,same]

end CanonicalResidual.PinSummary.ExteriorScope.CoveredPhaseInterface
