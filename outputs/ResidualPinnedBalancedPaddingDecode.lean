import ResidualPinnedBalancedPadding

namespace CanonicalResidual.PinnedBalancedPadding

open Cslib.Logic.PL Cslib.Complexity
open FourLiteralCollapse
open DenseLinearPadding (home localName)

set_option maxRecDepth 19500
set_option maxHeartbeats 2200000

def homeName (v : Nat) : Bool := v % 16 == 0

def homeRow (r : Row) : Bool := r.all fun l => homeName l.1

def paid (l : Lit) : Bool :=
  !homeName l.1 && (Balanced.template.value (l.1 % 16) == l.2)

def strip (f : Rows) : Rows :=
  CNF.relabel (·/16) (f.filter homeRow)

def recover (f : Rows) : Option Rows :=
  if f.all (fun r => homeRow r || r.any paid) then some (strip f) else none

private theorem home_code (v : Nat) : homeName (home v) = true := by
  have zero : home v % 16 = 0 := by unfold home; omega
  simp [homeName,zero]

private theorem decode_home (v : Nat) : home v / 16 = v := by unfold home; omega

private theorem lift_at (a : Nat → Bool) (v : Nat) :
    TemplatePadding.lift Balanced.template a (home v) = a v := by
  have zero : home v % 16 = 0 := by unfold home; omega
  simp [TemplatePadding.lift,zero,decode_home]

theorem root_clause (r : Row) {a b : Nat → Bool} (same : b ∘ home = a)
    (root : homeRow r = true) :
    (r.relabel (·/16)).eval a = r.eval b := by
  rw [Clause.eval_relabel]
  apply Clause.eval_congr
  intro l used
  have zero : l.1 % 16 = 0 := beq_iff_eq.mp (List.all_eq_true.mp root l used)
  have back : home (l.1 / 16) = l.1 := by unfold home; omega
  exact (congrFun same (l.1 / 16)).symm.trans (congrArg b back)

theorem recover_project {f g : Rows} (hit : recover f = some g) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ f.eval b = true) ↔ g.eval a = true := by
  unfold recover at hit
  split at hit
  next covered =>
    injection hit with sameG
    subst g
    constructor
    · rintro ⟨b,same,good⟩
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨q,seen,rfl⟩ := List.mem_map.mp hr
      obtain ⟨orig,root⟩ := List.mem_filter.mp seen
      exact (root_clause q same root).trans ((CNF.eval_eq_true_iff ..).mp good q orig)
    · intro good
      let b := TemplatePadding.lift Balanced.template a
      have same : b ∘ home = a := funext (lift_at a)
      refine ⟨b,same,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r hr
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp covered r hr) with root | supported
      · have kept : r.relabel (·/16) ∈ strip f := List.mem_map_of_mem (List.mem_filter.mpr ⟨hr,root⟩)
        exact (root_clause r same root).symm.trans ((CNF.eval_eq_true_iff ..).mp good _ kept)
      · obtain ⟨l,hl,mask⟩ := List.any_eq_true.mp supported
        obtain ⟨nonroot,truth⟩ := Bool.and_eq_true_iff.mp mask
        have nonzero : l.1 % 16 ≠ 0 := by
          intro zero
          simp [homeName,zero] at nonroot
        exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by
          simpa only [b,TemplatePadding.lift,ite_eq_right nonzero] using (beq_iff_eq.mp truth)⟩
  next => contradiction

theorem recover_sat {f g : Rows} (hit : recover f = some g) : f.Satisfiable ↔ g.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ home,(recover_project hit _).mp ⟨b,rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,good⟩ := (recover_project hit a).mpr model
    exact ⟨b,good⟩

private def localPaid (l : Lit) : Bool := (l.1 != 0) && (Balanced.template.value l.1 == l.2)

private theorem block_paid (p : Option Bool) {r : Row} (hr : r ∈ block p) :
    r.any localPaid = true := by
  have checked (q : Option Bool) : (block q).all (fun r => r.any localPaid) = true := by
    cases q with
    | none => decide +kernel
    | some b => cases b <;> decide +kernel
  exact List.all_eq_true.mp (checked p) r hr

private theorem root_relabel (r : Row) : homeRow (r.relabel home) = true := by
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hl
  exact home_code w.1

private theorem settled_paid (ps : Row) (v : Nat) {r : Row} (hr : r ∈ settled ps v) :
    r.any paid = true := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,witness⟩ := List.any_eq_true.mp (block_paid _ hq)
  have range := (block_row_shape _ hq).2 _ hl
  have remainder : localName v l.1 % 16 = l.1 := by unfold localName home; omega
  refine List.any_eq_true.mpr ⟨Prod.map (localName v) id l,List.mem_map_of_mem hl,?_⟩
  change (!(localName v l.1 % 16 == 0) &&
    (Balanced.template.value (localName v l.1 % 16) == l.2)) = true
  rwa [remainder]

private theorem paid_not_home {r : Row} (good : r.any paid = true) : homeRow r = false := by
  apply Bool.eq_false_of_not_eq_true
  intro root
  obtain ⟨l,hl,found⟩ := List.any_eq_true.mp good
  have source := List.all_eq_true.mp root l hl
  simp [paid,source] at found

theorem recover_restrict (f : Rows) (ps : Row) :
    recover (restrict f ps) = some (f.restrictList ps) := by
  rw [restrict_view]
  let old := f.restrictList ps
  let extra := f.distinctVars.flatMap (settled ps)
  have each (r : Row) (used : r ∈ extra) : r.any paid = true := by
    obtain ⟨v,_,here⟩ := List.mem_flatMap.mp used
    exact settled_paid ps v here
  have check : (old.relabel home ++ extra).all (fun r => homeRow r || r.any paid) = true := by
    apply List.all_eq_true.mpr
    intro r hr
    rcases List.mem_append.mp hr with parent | attached
    · obtain ⟨q,_,rfl⟩ := List.mem_map.mp parent
      simp [root_relabel]
    · simp [each r attached]
  change recover (old.relabel home ++ extra) = some old
  rw [recover,ite_eq_left check]
  congr 1
  have keep : (old.relabel home).filter homeRow = old.relabel home :=
    List.filter_eq_self.mpr (fun r hr => by
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
      exact root_relabel q)
  have skip : extra.filter homeRow = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr yes => Bool.false_ne_true ((paid_not_home (each r hr)).symm.trans yes))
  rw [strip,List.filter_append,keep,skip,List.append_nil]
  simp [CNF.relabel,Clause.relabel,List.map_map,Function.comp_def,Prod.map,decode_home]

#print axioms root_clause
#print axioms recover_project
#print axioms recover_sat
#print axioms recover_restrict

end CanonicalResidual.PinnedBalancedPadding
