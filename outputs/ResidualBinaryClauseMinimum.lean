import ResidualScopeGuardImplicationTableNative
import BinaryCoreBarrier

/-! A clause falsifiable in a binary context has a minimum-width
representation obtained by removing impossible and implied literals. -/
namespace CanonicalResidual.BinaryClauseMinimum

open Cslib Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build precedes)
open BoundaryStates (Fits PairTests extendFromPairTests)

set_option maxRecDepth 7900
set_option maxHeartbeats 5800000

abbrev Lit := Literal Nat
abbrev Row := Clause Nat

def Model (f : CNF Nat) (pins : Row) : Prop := ∃ a : Nat → Bool,f.eval a = true ∧ Fits a pins
def Entails (f : CNF Nat) (l r : Lit) : Prop := ∀ a : Nat → Bool,f.eval a = true → a l.1 = l.2 → a r.1 = r.2
def Relative (f : CNF Nat) (r s : Row) : Prop := ∀ a : Nat → Bool,f.eval a = true → (r.eval a = true ↔ s.eval a = true)
def Falsifiable (f : CNF Nat) (r : Row) : Prop := Model f (r.map Std.Sat.Literal.negate)

theorem table_exact {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) (l r : Lit) :
    precedes (build f) l r = true ↔ Entails f l r := by
  simpa only [Entails,CanonicalResidual.PinSummary.ExteriorScope.GuardAnchorOrder.Precedes,Literal.eval,beq_iff_eq] using
    CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.precedes_exact thin l r

theorem entails_trans {f : CNF Nat} {l m r : Lit} (first : Entails f l m) (second : Entails f m r) : Entails f l r :=
  fun a ha h => second a ha (first a ha h)

theorem negated_value (a : Nat → Bool) (l : Lit) : a l.negate.1 = l.negate.2 ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨x,b⟩
  change a x = !b ↔ a x ≠ b
  cases b <;> cases a x <;> decide

theorem double_negate (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

theorem literal_live {f : CNF Nat} {l : Lit} : Model f [l] ↔ ¬ Entails f l l.negate := by
  constructor
  · rintro ⟨a,valid,pinned⟩ forced
    have on := pinned _ List.mem_cons_self
    exact (negated_value a l).mp (forced a valid on) on
  · intro open_
    by_contra impossible
    apply open_
    intro a valid on
    exact (impossible ⟨a,valid,fun t used => (List.mem_singleton.mp used).symm ▸ on⟩).elim

theorem pair_live {f : CNF Nat} {l r : Lit} : Model f [l,r] ↔ ¬ Entails f l r.negate := by
  constructor
  · rintro ⟨a,valid,pinned⟩ forced
    exact (negated_value a r).mp (forced a valid (pinned _ List.mem_cons_self))
      (pinned _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro open_
    by_contra impossible
    apply open_
    intro a valid left
    apply (negated_value a r).mpr
    intro right
    apply impossible
    refine ⟨a,valid,fun t used => ?_⟩
    rcases List.mem_cons.mp used with same | tail
    · exact same.symm ▸ left
    · exact (List.mem_singleton.mp tail).symm ▸ right

theorem false_iff_fits (a : Nat → Bool) (r : Row) : r.eval a = false ↔ Fits a (r.map Std.Sat.Literal.negate) := by
  simp only [Bool.eq_false_iff,ne_eq,Clause.eval_eq_true_iff,not_exists,not_and,Fits,List.forall_mem_map,negated_value]

theorem falsifiable_iff (f : CNF Nat) (r : Row) : Falsifiable f r ↔ ∃ a : Nat → Bool,f.eval a = true ∧ r.eval a = false :=
  exists_congr (fun a => and_congr_right (fun _ => (false_iff_fits a r).symm))

private theorem extend_pin {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) {ps : Row} {l : Lit}
    (rest : Model f ps) (one : Model f [l]) (pairs : ∀ p ∈ ps,Model f [l,p]) : Model f (l::ps) := by
  apply extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority f thin)
  intro tests size sub
  by_cases anchored : l ∈ tests
  · have cover : ∃ a : Nat → Bool,f.eval a = true ∧ Fits a tests := by
      rcases tests with _ | ⟨x,_ | ⟨y,_ | ⟨z,zs⟩⟩⟩
      · exact (List.not_mem_nil anchored).elim
      · have same := List.mem_singleton.mp anchored
        exact same ▸ one
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at anchored
        rcases anchored with same | same
        · subst x
          by_cases same : y = l
          · obtain ⟨a,valid,holds⟩ := one
            exact ⟨a,valid,fun p used => by
              have eq : p = l := by simpa [same] using used
              exact eq.symm ▸ holds _ List.mem_cons_self⟩
          · have inTail : y ∈ ps := (List.mem_cons.mp (sub y (List.mem_cons_of_mem _ List.mem_cons_self))).resolve_left same
            exact pairs _ inTail
        · subst y
          by_cases same : x = l
          · obtain ⟨a,valid,holds⟩ := one
            exact ⟨a,valid,fun p used => by
              have eq : p = l := by simpa [same] using used
              exact eq.symm ▸ holds _ List.mem_cons_self⟩
          · have inTail : x ∈ ps := (List.mem_cons.mp (sub x List.mem_cons_self)).resolve_left same
            obtain ⟨a,valid,holds⟩ := pairs _ inTail
            refine ⟨a,valid,fun p used => ?_⟩
            rcases List.mem_cons.mp used with equal | last
            · exact holds _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr equal))
            · exact holds _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp last)))
      · simp at size
    exact cover
  · obtain ⟨a,valid,pinned⟩ := rest
    exact ⟨a,valid,fun x used => pinned x ((List.mem_cons.mp (sub x used)).resolve_left (fun eq => anchored (eq ▸ used)))⟩

theorem force_one_of_row {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) {r : Row} {l : Lit}
    (canFail : Falsifiable f r) (canHold : Model f [l]) :
    (∀ a : Nat → Bool,f.eval a = true → a l.1 = l.2 → r.eval a = true) ↔ ∃ x ∈ r, Entails f l x := by
  constructor
  · intro forced
    by_contra no
    have pairs : ∀ p ∈ r.map Std.Sat.Literal.negate,Model f [l,p] := by
      intro p used
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp used
      apply pair_live.mpr
      intro entails
      apply no
      refine ⟨x,h,?_⟩
      simpa only [double_negate] using entails
    obtain ⟨a,valid,pinned⟩ := extend_pin thin canFail canHold pairs
    have bad := (false_iff_fits a r).mpr (fun p used => pinned p (List.mem_cons_of_mem _ used))
    have yes := forced a valid (pinned _ List.mem_cons_self)
    simp [bad] at yes
  · rintro ⟨x,used,force⟩ a valid on
    exact (Clause.eval_eq_true_iff ..).mpr ⟨x,used,force a valid on⟩

def Irredundant (f : CNF Nat) (r : Row) : Prop :=
  ∀ l ∈ r,∀ s ∈ r,l ≠ s → ¬ Entails f l s

theorem equivalent_width_lower {f : CNF Nat} (thin : ∀ r ∈ f,r.length ≤ 2) {r s : Row}
    (falsifiable : Falsifiable f r) (viable : ∀ l ∈ r,Model f [l]) (unique : r.Nodup)
    (independent : Irredundant f r) (same : Relative f r s) : r.length ≤ s.length := by
  classical
  let R := ↥r.toFinset
  let S := ↥s.toFinset
  have failsS : Falsifiable f s := by
    obtain ⟨a,model,off⟩ := (falsifiable_iff f r).mp falsifiable
    exact (falsifiable_iff f s).mpr ⟨a,model,Bool.eq_false_iff.mpr (fun yes => by
      have impossible := (same a model).mpr yes
      simp [off] at impossible)⟩
  have forwards (l : R) : ∃ t : S,Entails f l.val t.val := by
    have used := List.mem_toFinset.mp l.property
    obtain ⟨t,seen,force⟩ := (force_one_of_row thin failsS (viable _ used)).mp
      (fun a valid yes => (same a valid).mp ((Clause.eval_eq_true_iff ..).mpr ⟨l.val,used,yes⟩))
    exact ⟨⟨t,List.mem_toFinset.mpr seen⟩,force⟩
  choose key implies using forwards
  have back (l : R) : Entails f (key l).val l.val := by
    have keyLive : Model f [(key l).val] := by
      obtain ⟨a,valid,on⟩ := viable _ (List.mem_toFinset.mp l.property)
      exact ⟨a,valid,fun t used => (List.mem_singleton.mp used).symm ▸ implies l a valid (on _ List.mem_cons_self)⟩
    obtain ⟨u,used,force⟩ := (force_one_of_row thin falsifiable keyLive).mp
      (fun a valid yes => (same a valid).mpr ((Clause.eval_eq_true_iff ..).mpr ⟨(key l).val,List.mem_toFinset.mp (key l).property,yes⟩))
    have eq : l.val = u := Classical.byContradiction (fun apart => independent _ (List.mem_toFinset.mp l.property) _ used apart
      (entails_trans (implies l) force))
    exact eq.symm ▸ force
  have injective : Function.Injective key := by
    intro l m eq
    apply Subtype.ext
    by_contra apart
    exact independent _ (List.mem_toFinset.mp l.property) _ (List.mem_toFinset.mp m.property) apart
      (entails_trans (implies l) (eq.symm ▸ back m))
  have count := Fintype.card_le_of_injective key injective
  have lower : Fintype.card R = r.length := (Fintype.card_coe r.toFinset).trans (List.toFinset_card_of_nodup unique)
  have upper : Fintype.card S ≤ s.length := (Fintype.card_coe s.toFinset).le.trans (List.toFinset_card_le s)
  exact (lower.symm.le.trans count).trans upper

end CanonicalResidual.BinaryClauseMinimum
