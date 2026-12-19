import ResidualLocalBinaryProjection

namespace CanonicalResidual.LocalClauseRepair.BinaryProjection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open PinSummary.ExteriorScope
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open TwoTerminal (outsideRows mem_local mem_outside)

set_option maxRecDepth 6200
set_option maxHeartbeats 1200000
attribute [local irreducible] build ProjectedPins.Shared.check

theorem family_projects {q : Job} (three : q.2.length = 3) (a : Nat → Bool) :
    (∃ p ∈ family q, p.eval a = true) ↔
      ∃ b : Nat → Bool, (nearby q).eval b = true ∧ ∀ v ∉ scope q.2, b v = a v := by
  constructor
  · rintro ⟨p,used,model⟩
    obtain ⟨w,hw,rfl⟩ := mem_family.mp used
    have assigned := assignment_scope three hw
    exact ⟨CNF.applyAssignList w a,(CNF.eval_restrictList ..).symm.trans model,
      fun v off => applyAssignList_outside w a v (assigned.symm ▸ off)⟩
  · rintro ⟨b,model,away⟩
    let w := (scope q.2).map (fun v => (v,b v))
    have same : w.map Prod.fst = scope q.2 := by simp [w,List.map_map,Function.comp_def]
    have addressed : pinned w b := by
      intro l hl
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
      rfl
    have assigned : CNF.applyAssignList w a = b :=
      applyAssignList_same addressed (fun v off => (away v (same ▸ off)).symm)
    refine ⟨(nearby q).restrictList w,mem_family.mpr ⟨w,contains_assignment three b,rfl⟩,?_⟩
    simpa only [CNF.eval_restrictList,assigned] using model

def outside (q : Job) : CNF Nat := outsideRows q.1 (scope q.2)

def trim (q : Job) (g : CNF Nat) : CNF Nat :=
  let table := build (exteriorBinary q)
  (g.filter (fun r => ProjectedPins.Shared.check table (negations r))).dedup

def replaceWith (q : Job) (g : CNF Nat) : CNF Nat := outside q ++ trim q g

theorem trim_exact {q : Job} {g : CNF Nat} {a : Nat → Bool}
    (old : (outside q).eval a = true) : (trim q g).eval a = true ↔ g.eval a = true := by
  have exterior : (exteriorBinary q).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp old r (List.mem_filter.mp hr).1)
  have thin : ∀ r ∈ exteriorBinary q, r.length ≤ 2 := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  constructor
  · intro kept
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r used
    apply Bool.eq_true_of_not_eq_false
    intro off
    have compatible : ProjectedPins.Shared.check (build (exteriorBinary q)) (negations r) = true :=
      (GuardedPrivateEnvelope.pins_exact thin _).mpr ⟨a,exterior,(negations_exact ..).mpr off⟩
    have copy : r ∈ trim q g := List.mem_dedup.mpr (List.mem_filter.mpr ⟨used,compatible⟩)
    exact Bool.false_ne_true (off.symm.trans ((CNF.eval_eq_true_iff ..).mp kept r copy))
  · intro all
    exact (CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp all r (List.mem_filter.mp (List.mem_dedup.mp hr)).1)

theorem replacement_of_exact {q : Job} {g : CNF Nat} (three : q.2.length = 3)
    (meaning : ∀ a, g.eval a = true ↔ Allowed q a) (a : Nat → Bool) :
    (replaceWith q g).eval a = true ↔
      ∃ b : Nat → Bool, q.1.eval b = true ∧ ∀ v ∉ scope q.2, b v = a v := by
  have agreeOutside {b : Nat → Bool} (same : ∀ v ∉ scope q.2, b v = a v) :
      (outside q).eval b = (outside q).eval a := by
    apply CNF.eval_congr
    intro v present
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp present
    exact same v ((mem_outside.mp hr).2 (v,bit) hl)
  rw [replaceWith,CNF.eval_append,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨old,new⟩
    have allowed := (meaning a).mp ((trim_exact old).mp new)
    obtain ⟨b,localModel,same⟩ := (family_projects three a).mp allowed.2
    refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,same⟩
    intro r hr
    cases touched : TwoTerminal.touches (scope q.2) r with
    | true => exact (CNF.eval_eq_true_iff ..).mp localModel r (List.mem_filter.mpr ⟨hr,touched⟩)
    | false =>
      have far : (outside q).eval b = true := (agreeOutside same).trans old
      exact (CNF.eval_eq_true_iff ..).mp far r (List.mem_filter.mpr ⟨hr,by simp [touched]⟩)
  · rintro ⟨b,model,same⟩
    have oldb : (outside q).eval b = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_outside.mp hr).1)
    have old : (outside q).eval a = true := (agreeOutside same).symm.trans oldb
    have guard : (exteriorBinary q).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp old r (List.mem_filter.mp hr).1)
    have stored : (nearby q).eval b = true :=
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_local.mp hr).1)
    have boundary := (family_projects three a).mpr ⟨b,stored,same⟩
    exact ⟨old,(trim_exact old).mpr ((meaning a).mpr ⟨guard,boundary⟩)⟩

theorem replacement_projects {q : Job} (three : q.2.length = 3) (short : WidthThree q)
    (cert : exactCheck q = true) (a : Nat → Bool) :
    (replaceWith q (summary q)).eval a = true ↔
      ∃ b : Nat → Bool, q.1.eval b = true ∧ ∀ v ∉ scope q.2, b v = a v :=
  replacement_of_exact three ((exactCheck_iff three short).mp cert) a

def shape (q : Job) : Bool :=
  OneSAT.exactClauseCheck q.2 && q.1.all (fun r => decide (r.length ≤ 3))

theorem shape_exact (q : Job) : shape q = true ↔ q.2.IsExactThreeDistinct ∧ WidthThree q := by
  simp [shape,OneSAT.exactClauseCheck_iff,Clause.IsExactThreeDistinct,WidthThree,List.all_eq_true]

def project (q : Job) : Option (CNF Nat) :=
  if shape q then
    let ps := family q
    let g := summaryWith q ps
    if exactWith g ps then some (replaceWith q g) else none
  else none

theorem project_receipt {q : Job} {g : CNF Nat} (selected : project q = some g) :
    q.2.IsExactThreeDistinct ∧ WidthThree q ∧ exactCheck q = true ∧ g = replaceWith q (summary q) := by
  cases shapeHit : shape q with
  | false => simp [project,shapeHit] at selected
  | true =>
    cases exactHit : exactCheck q with
    | false => simp [project,shapeHit,show exactWith (summaryWith q (family q)) (family q) = false from exactHit] at selected
    | true =>
      have both := (shape_exact q).mp shapeHit
      have eq : replaceWith q (summary q) = g := by
        simpa [project,summary,shapeHit,show exactWith (summaryWith q (family q)) (family q) = true from exactHit]
          using selected
      exact ⟨both.1,both.2,rfl,eq.symm⟩

theorem project_exact {q : Job} {g : CNF Nat} (selected : project q = some g) (a : Nat → Bool) :
    g.eval a = true ↔ ∃ b : Nat → Bool, q.1.eval b = true ∧ ∀ v ∉ scope q.2, b v = a v := by
  obtain ⟨ternary,short,cert,rfl⟩ := project_receipt selected
  exact replacement_projects ternary.length_eq short cert a

theorem project_sat {q : Job} {g : CNF Nat} (selected : project q = some g) :
    g.Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,valid⟩
    obtain ⟨b,model,_⟩ := (project_exact selected a).mp valid
    exact ⟨b,model⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(project_exact selected a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem project_eliminates {q : Job} {g : CNF Nat} (selected : project q = some g) :
    ∀ v ∈ g.vars, v ∈ surface q := by
  obtain ⟨_,_,_,rfl⟩ := project_receipt selected
  intro v used
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with external | new
  · have data := mem_outside.mp external
    exact (mem_surface q v).mpr ⟨CNF.mem_vars.mpr ⟨r,data.1,b,hl⟩,data.2 (v,b) hl⟩
  · have old := (List.mem_filter.mp (List.mem_dedup.mp new)).1
    have fromCatalog := (List.mem_filter.mp old).1
    exact ((BinaryCoreSummary.catalog_spec ..).mp fromCatalog).2 (v,b) hl

def bits (f : CNF Nat) : Nat := (encCNF f).length

def reducing (q : Job) : Option (CNF Nat) :=
  (project q).filter (fun g => decide (bits g < bits q.1))

def pick (f : CNF Nat) : Option (CNF Nat) := f.findSome? (fun r => reducing (f,r))

def step (f : CNF Nat) : CNF Nat := (pick f).getD f

def saturate (f : CNF Nat) : CNF Nat := step^[bits f] f

theorem pick_exact {f g : CNF Nat} (chosen : pick f = some g) :
    g.Satisfiable ↔ f.Satisfiable := by
  obtain ⟨r,_,hr⟩ := List.exists_of_findSome?_eq_some chosen
  cases found : project (f,r) with
  | none => simp [reducing,found] at hr
  | some h =>
    simp [reducing,found] at hr
    exact project_sat (found.trans (congrArg some hr.1))

theorem pick_decreases {f g : CNF Nat} (chosen : pick f = some g) : bits g < bits f := by
  obtain ⟨r,_,hr⟩ := List.exists_of_findSome?_eq_some chosen
  cases found : project (f,r) with
  | none => simp [reducing,found] at hr
  | some h =>
    have data : h = g ∧ bits g < bits f := by simpa [reducing,found] using hr
    exact data.2

theorem step_exact (f : CNF Nat) : (step f).Satisfiable ↔ f.Satisfiable := by
  cases chosen : pick f with
  | none => simp [step,chosen]
  | some g => simpa [step,chosen] using pick_exact chosen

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

end CanonicalResidual.LocalClauseRepair.BinaryProjection
