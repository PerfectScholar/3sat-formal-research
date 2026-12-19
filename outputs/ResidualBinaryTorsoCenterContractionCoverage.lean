import ResidualBinaryTorsoCenterContractionNative

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterContraction

open Cslib.Logic.PL
open PairedCenters (centerQuery)
open TwinCenters (center wire anchors anchor_lt_center mem_anchors)

private theorem old_untouched (q : Query) {r : Clause Nat} (hr : r ∈ q.1) :
    touches (center q,center q+1) r = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,hl,atCenter⟩ := List.any_eq_true.mp yes
  have live : l.1 ∈ anchors q := (mem_anchors ..).mpr (.inr (.inr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)))
  have lt := anchor_lt_center live
  simp [show l.1 ≠ center q by omega,show l.1 ≠ center q+1 by omega] at atCenter

private theorem paired_hit (h x : Nat) : dropped (h,h+1) (wire h x) = true ∧
    dropped (h,h+1) (Symmetric.flipped (wire h x)) = true := by
  simp [dropped,hit,wire,Symmetric.flipped,Std.Sat.Literal.negate]

private theorem paired_touches (h x : Nat) : touches (h,h+1) (wire h x) = true ∧
    touches (h,h+1) (Symmetric.flipped (wire h x)) = true := by
  simp [touches,wire,Symmetric.flipped,Std.Sat.Literal.negate]

theorem strip_paired (q : Query) : strip (centerQuery q) = some q.1 := by
  apply strip_some.mpr
  constructor
  · intro r hr
    change accepted (center q,center q+1) r = true
    rcases List.mem_append.mp hr with lhs | hn
    · rcases List.mem_append.mp lhs with old | hp
      · simp [accepted,old_untouched q old]
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
        simp [accepted,(paired_hit (center q) v).1]
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hn
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
      simp [accepted,(paired_hit (center q) v).2]
  · let keep (r : Clause Nat) := !touches (center q,center q+1) r
    change (((q.1 ++ TwinCenters.wires q) ++ PairedCenters.negative q).filter keep) = q.1
    rw [List.filter_append,List.filter_append]
    have old : q.1.filter keep = q.1 := List.filter_eq_self.mpr fun r hr => by simp [keep,old_untouched q hr]
    have pos : (TwinCenters.wires q).filter keep = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
      simp [keep,(paired_touches (center q) v).1]
    have neg : (PairedCenters.negative q).filter keep = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
      simp [keep,(paired_touches (center q) v).2]
    rw [old,pos,neg,List.append_nil,List.append_nil]

private theorem seen_wire {q : Query} {v : Nat} (h : v ∈ anchors q) :
    link (centerQuery q).2 v ∈ (centerQuery q).1 ∧ Symmetric.flipped (link (centerQuery q).2 v) ∈ (centerQuery q).1 :=
  ⟨List.mem_append_left _ (TwinCenters.wire_mem h),
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem h))⟩

theorem guard_paired (q : Query) : hasGuard (centerQuery (Guards.attach q true)) = true := by
  let body := Guards.attach q true
  let raw := centerQuery body
  have guardRows : Guards.screen q.2 true ⊆ raw.1 := fun r hr =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))
  apply List.any_eq_true.mpr
  refine ⟨[(q.2.1,true),(q.2.2,true)],guardRows List.mem_cons_self,?_⟩
  change witnessed raw q.2 = true
  apply List.all_eq_true.mpr
  intro r hr
  apply List.contains_iff_mem.mpr
  have w₁ := seen_wire (q := body) ((mem_anchors ..).mpr (.inl rfl))
  have w₂ := seen_wire (q := body) ((mem_anchors ..).mpr (.inr (.inl rfl)))
  rcases List.mem_append.mp hr with bound | wireRows
  · exact guardRows bound
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at wireRows
    rcases wireRows with rfl | rfl | rfl | rfl
    · exact w₁.1
    · exact w₁.2
    · exact w₂.1
    · exact w₂.2

theorem prepare_paired (q : Query) : prepare (centerQuery (Guards.attach q true)) = some (Guards.attach q true).1 := by
  apply prepare_some.mpr
  refine ⟨?_,strip_paired _,guard_paired q⟩
  change center (Guards.attach q true) ≠ center (Guards.attach q true)+1
  omega

theorem plan_accepts_paired (q : Query) : ∃ r, plan (centerQuery (Guards.attach q true)).1 = some r := by
  let body := Guards.attach q true
  apply plan_has_body _ (prepare_paired q)
  apply mem_candidates.mpr
  refine ⟨?_,?_⟩ <;> apply CNF.mem_distinctVars.mpr
  · exact (PairedCenters.mem_reinforce ..).mpr (.inr (.inl rfl))
  · exact (PairedCenters.mem_reinforce ..).mpr (.inr (.inr rfl))

private def source : CNF Nat := [[(0,false)]] ++ Guards.screen (0,1) true
private def padding : CNF Nat :=
  [link (2,3) 0,Symmetric.flipped (link (2,3) 0),link (2,3) 1,Symmetric.flipped (link (2,3) 1)]

def control : Query := (source ++ padding,(2,3))

def changed : Query := (source ++ [(0,true),(2,false),(3,true)] :: padding.tail,(2,3))

theorem same_support : control.1.map (List.map Prod.fst) = changed.1.map (List.map Prod.fst) := rfl

theorem control_reduces : prepare control = some source := rfl

theorem changed_refused : strip changed = none ∧ prepare changed = none := ⟨rfl,rfl⟩

theorem control_distinct_both : admits control (false,true) ∧ admits control (true,false) := by
  have yes : source.Satisfiable := ⟨fun v => v == 1,rfl⟩
  exact ⟨(prepare_admits control_reduces _).mpr ⟨Bool.noConfusion,yes⟩,
    (prepare_admits control_reduces _).mpr ⟨Bool.noConfusion,yes⟩⟩

theorem changed_distinct_only_one : admits changed (false,true) ∧ ¬ admits changed (true,false) := by
  refine ⟨⟨fun v => v == 1 || v == 3,rfl,rfl,rfl⟩,?_⟩
  rintro ⟨a,model,x,y⟩
  have first := (CNF.eval_eq_true_iff ..).mp model [(0,false)] (by decide)
  have selected := (CNF.eval_eq_true_iff ..).mp model [(0,true),(2,false),(3,true)] (by decide)
  change a 2 = true at x
  change a 3 = false at y
  have zero : a 0 = false := by simpa [Clause.eval_cons,Literal.eval] using first
  simp [Clause.eval_cons,Literal.eval,zero,x,y] at selected

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterContraction

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.BinaryTorsoPath

theorem raw_profile_replays_once (p : Located) :
    TwoCut.CenterContraction.profile (pairedGuardQuery p) = some (onceProfile p) := by
  rw [TwoCut.CenterContraction.profile,pairedGuardQuery,TwoCut.CenterContraction.prepare_paired]
  rfl

theorem P_eq_NP_if_raw_center_solver_total
    (total : ∀ p, Admissible p → (TwoCut.CenterContraction.solve (pairedGuardQuery p).1).isSome = true)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let answer (q : TwoCut.Query) := (TwoCut.CenterContraction.solve q.1).getD false
  have run := TwoCut.CenterContraction.solve_poly.comp (fst encCNF (encPair encNat encNat))
  have cost : ComputableInPolyTime answer (encPair encCNF (encPair encNat encNat)) encBool :=
    optionGetDWithInput run (const false)
  apply P_eq_NP_of_one_paired_center_cell_solver answer cost _ enc
  intro p hp
  have whole : (pairedGuardQuery p).1.Satisfiable ↔ (guarded p true).Satisfiable := TwoCut.PairedCenters.reinforce_sat _
  have cell : TwoCut.admits (pairedGuardQuery p) (false,true) ↔ Pinned (regionQuery p) := by
    simpa using opposite_paired_center_profile p (false,true)
  cases h : TwoCut.CenterContraction.solve (pairedGuardQuery p).1 with
  | none =>
    have bad := total p hp
    simp [h] at bad
  | some b =>
    simpa only [answer,h,Option.getD_some] using
      ((TwoCut.CenterContraction.solve_exact h).trans (whole.trans ((different_guard_sat p).trans cell.symm)))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage.SingleScope
