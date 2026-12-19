import ResidualColourPaletteBoundaryGateWitnessSemanticRootsSolver

/-! A target can be falsified against two premise rows exactly when
two compatible surviving literals can be selected under its denials. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build precedes)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
  (Holds)
open Support (Scope Setup)

set_option maxRecDepth 6500
set_option maxHeartbeats 2000000

def permits (q : (Oracle × Clause Nat) × Lit) : Bool :=
  q.1.2.all fun x => !precedes q.1.1 q.2 x

def options (q : (Oracle × Clause Nat) × Clause Nat) : Clause Nat :=
  q.2.filter fun l => permits (q.1,l)

def entailsTwo (q : Oracle × Clause Nat × Clause Nat × Clause Nat) : Bool :=
  PairTest.incompatible (q.1,options ((q.1,q.2.2.2),q.2.1),options ((q.1,q.2.2.2),q.2.2.1))

private theorem pair_swap {b : CNF Nat} {p q : Lit} (both : BinaryClauseMinimum.Model b [p,q]) :
    BinaryClauseMinimum.Model b [q,p] := by
  obtain ⟨a,base,agrees⟩ := both
  exact ⟨a,base,fun l hl => agrees l (by simpa [List.mem_cons,or_comm] using hl)⟩

private theorem select_pins {b : CNF Nat} {xs ys : Clause Nat} (sub : xs ⊆ ys)
    (fit : BinaryClauseMinimum.Model b ys) : BinaryClauseMinimum.Model b xs := by
  obtain ⟨a,base,agrees⟩ := fit
  exact ⟨a,base,fun l hl => agrees l (sub hl)⟩

private theorem join_pins {b : CNF Nat} (thin : Binary b) {xs ys : Clause Nat}
    (left : BinaryClauseMinimum.Model b xs) (right : BinaryClauseMinimum.Model b ys)
    (cross : ∀ l ∈ xs, ∀ m ∈ ys, BinaryClauseMinimum.Model b [l,m]) :
    BinaryClauseMinimum.Model b (xs ++ ys) := by
  apply BoundaryStates.extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority b thin)
  intro pins small sub
  rcases pins with _ | ⟨l,_ | ⟨m,tail⟩⟩
  · exact select_pins (by simp) left
  · rcases List.mem_append.mp (sub l List.mem_cons_self) with here | there
    · exact select_pins (by intro r used; obtain rfl := List.mem_singleton.mp used; exact here) left
    · exact select_pins (by intro r used; obtain rfl := List.mem_singleton.mp used; exact there) right
  · have no : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small; omega)
    subst tail
    have first := List.mem_append.mp (sub l List.mem_cons_self)
    have second := List.mem_append.mp (sub m (List.mem_cons_of_mem _ List.mem_cons_self))
    rcases first with hl | hl <;> rcases second with hm | hm
    · exact select_pins (by simp [List.cons_subset,hl,hm]) left
    · exact cross l hl m hm
    · exact pair_swap (cross m hm l hl)
    · exact select_pins (by simp [List.cons_subset,hl,hm]) right

private theorem cross_model {b : CNF Nat} (thin : Binary b) {w : Clause Nat} {l : Lit}
    (pass : permits ((build b,w),l) = true) :
    ∀ x ∈ w.map Std.Sat.Literal.negate, BinaryClauseMinimum.Model b [l,x] := by
  intro x used
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
  have notEdge : precedes (build b) l p = false := by
    simpa only [Bool.not_eq_true'] using List.all_eq_true.mp pass p hp
  apply BinaryClauseMinimum.pair_live.mpr
  intro yes
  have edge := (BinaryClauseMinimum.table_exact thin l p).mpr (by
    simpa only [BinaryClauseMinimum.double_negate] using yes)
  exact Bool.false_ne_true (notEdge.symm.trans edge)

theorem filtered_model_iff {b : CNF Nat} (thin : Binary b) (u v w : Clause Nat)
    (falsifiable : BinaryClauseMinimum.Falsifiable b w) :
    (b ++ [options ((build b,w),u),options ((build b,w),v)]).Satisfiable ↔
      ∃ a : Nat → Bool,(b ++ [u,v]).eval a = true ∧ w.eval a = false := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨base,left,right⟩ : b.eval a = true ∧
        (options ((build b,w),u)).eval a = true ∧ (options ((build b,w),v)).eval a = true := by
      simpa [CNF.eval_append,CNF.eval_cons,Bool.and_eq_true] using model
    obtain ⟨l,hl,al⟩ := (Clause.eval_eq_true_iff ..).mp left
    obtain ⟨m,hm,am⟩ := (Clause.eval_eq_true_iff ..).mp right
    have pinned : BinaryClauseMinimum.Model b [l,m] :=
      ⟨a,base,fun x hx => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl
        · exact al
        · exact am⟩
    have lCross := cross_model thin (List.mem_filter.mp hl).2
    have mCross := cross_model thin (List.mem_filter.mp hm).2
    obtain ⟨a',good,kept⟩ := join_pins thin pinned falsifiable (by
      intro p hp q hq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl
      · exact lCross q hq
      · exact mCross q hq)
    have lu : u.eval a' = true := (Clause.eval_eq_true_iff ..).mpr
      ⟨l,(List.mem_filter.mp hl).1,kept _ (List.mem_append_left _ List.mem_cons_self)⟩
    have mv : v.eval a' = true := (Clause.eval_eq_true_iff ..).mpr
      ⟨m,(List.mem_filter.mp hm).1,kept _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
    exact ⟨a',by simp [CNF.eval_append,CNF.eval_cons,good,lu,mv],
      (BinaryClauseMinimum.false_iff_fits a' w).mpr (fun q hq => kept q (List.mem_append_right _ hq))⟩
  · rintro ⟨a,model,denied⟩
    obtain ⟨base,left,right⟩ : b.eval a = true ∧ u.eval a = true ∧ v.eval a = true := by
      simpa [CNF.eval_append,CNF.eval_cons,Bool.and_eq_true] using model
    have permitted (l : Lit) (truth : a l.1 = l.2) : permits ((build b,w),l) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      rw [Bool.not_eq_true',Bool.eq_false_iff]
      intro clash
      have forced := (BinaryClauseMinimum.table_exact thin l p).mp clash a base truth
      exact Bool.false_ne_true (denied.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨p,hp,forced⟩))
    have keep (r : Clause Nat) (yes : r.eval a = true) : (options ((build b,w),r)).eval a = true := by
      obtain ⟨l,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp yes
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_filter.mpr ⟨hl,permitted l truth⟩,truth⟩
    exact ⟨a,by simp [CNF.eval_append,CNF.eval_cons,base,keep u left,keep v right]⟩

theorem entailsTwo_exact {b : CNF Nat} (thin : Binary b) (u v w : Clause Nat)
    (falsifiable : BinaryClauseMinimum.Falsifiable b w) :
    entailsTwo (build b,u,v,w) = true ↔ BinarySubclause.Entails (b ++ [u,v]) w := by
  unfold entailsTwo
  rw [PairTest.incompatible_iff thin,filtered_model_iff thin u v w falsifiable]
  constructor
  · intro no a base
    by_contra off
    exact no ⟨a,base,Bool.eq_false_iff.mpr off⟩
  · rintro entails ⟨a,base,off⟩
    exact Bool.false_ne_true (off.symm.trans (entails a base))

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands
