import ResidualLinearPacketSyndromeWedgePairFusionProgress
import ResidualLinearPacketSyndromeWedgePairFusionNative

/-! A joint round keeps one certified parity equation, then reruns unary
feedback. Its two source wedges pay for the added equation. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Joint

open Cslib.Logic.PL Cslib.Complexity
open PairBatch.SignSplit.Graph (MenuModel menuModel_exact)

set_option maxHeartbeats 2150000
set_option maxRecDepth 12000

def tags (q : Query) : List Tag := ((signatures q).map normalize).dedup

def select (q : Query) : Option Pin :=
  let ts := tags q
  ts.findSome? (fun a => ts.findSome? (fuse a))

theorem select_sound {q : Query} {pin : Pin} (hit : select q = some pin) : pin ∈ learn q := by
  obtain ⟨a,ha,inner⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨b,hb,pair⟩ := List.exists_of_findSome?_eq_some inner
  exact List.mem_dedup.mpr (pairs_spec.mpr ⟨a,ha,b,hb,pair⟩)

theorem select_none_iff (q : Query) : select q = none ↔ learn q = [] := by
  simp only [select,List.findSome?_eq_none_iff]
  constructor
  · intro no
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro pin used
    obtain ⟨a,ha,b,hb,pair⟩ := pairs_spec.mp (List.mem_dedup.mp used)
    have absent := no a ha b hb
    rw [absent] at pair
    contradiction
  · intro noneReady a ha b hb
    cases hit : fuse a b with
    | none => rfl
    | some pin =>
      have used : pin ∈ learn q :=
        List.mem_dedup.mpr (pairs_spec.mpr ⟨a,ha,b,hb,hit⟩)
      rw [noneReady] at used
      exact (List.not_mem_nil used).elim

def appendOne (q : Query) (pin : Pin) : Query := (q.1 ++ [pin],q.2)

theorem appendOne_exact {q : Query} {pin : Pin} (learned : pin ∈ learn q) :
    Models (appendOne q pin) ↔ Models q := by
  constructor
  · rintro ⟨p,board,rows⟩
    exact ⟨p,fun e he => board e (List.mem_append_left _ he),rows⟩
  · intro sat
    obtain ⟨p,board,rows⟩ := (add_exact q).mpr sat
    refine ⟨p,?_,rows⟩
    intro e he
    apply board e
    rcases List.mem_append.mp he with old | only
    · exact List.mem_append_left _ old
    · obtain rfl := List.mem_singleton.mp only
      exact List.mem_append_right _ learned

def advance (q : Query) : Query :=
  match select q with
  | none => q
  | some pin => Feedback.close (appendOne q pin)

theorem advance_exact (q : Query) : Models (advance q) ↔ Models q := by
  unfold advance
  split <;> rename_i hit
  · rfl
  · exact (Feedback.close_exact _).trans (appendOne_exact (select_sound hit))

theorem advance_stable {q : Query} (stable : Feedback.step q = q) :
    Feedback.step (advance q) = advance q := by
  unfold advance
  split
  · exact stable
  · exact Feedback.close_fixed _

theorem advance_sublist (q : Query) : (advance q).2.Sublist q.2 := by
  unfold advance
  split
  · exact List.Sublist.refl _
  · exact (Feedback.rounds_geometry _ _).1

private theorem drop_two {xs ys : List Wedge} (sub : xs.Sublist ys) {w v : Wedge}
    (hw : w ∈ ys) (hv : v ∈ ys) (two : w ≠ v) (goneW : w ∉ xs) (goneV : v ∉ xs) :
    xs.length + 2 ≤ ys.length := by
  let keep : Wedge → Bool := fun a => a != w && a != v
  have stays : xs.filter keep = xs := List.filter_eq_self.mpr (by
    intro a ha
    have aw : a ≠ w := fun eq => goneW (eq ▸ ha)
    have av : a ≠ v := fun eq => goneV (eq ▸ ha)
    simp [keep,aw,av])
  have short : xs.length ≤ (ys.filter keep).length := by
    have filtered := sub.filter keep
    rw [stays] at filtered
    exact filtered.length_le
  have both : [w,v] ⊆ ys.filter (fun a => !keep a) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | last
    · exact List.mem_filter.mpr ⟨hw,by simp [keep]⟩
    · obtain rfl := List.mem_singleton.mp last
      exact List.mem_filter.mpr ⟨hv,by simp [keep]⟩
  have many : 2 ≤ (ys.filter (fun a => !keep a)).length :=
    (show ([w,v] : List Wedge).Nodup by simp [two]).length_le_of_subset both
  have all := List.length_eq_length_filter_add (l := ys) keep
  omega

private theorem close_sublist_step {q : Query} (nonempty : q.2 ≠ []) :
    (Feedback.close q).2.Sublist (Feedback.step q).2 := by
  unfold Feedback.close
  cases h : q.2.length with
  | zero => exact (nonempty (List.length_eq_zero_iff.mp h)).elim
  | succ n =>
    rw [Function.iterate_succ_apply]
    exact (Feedback.rounds_geometry (Feedback.step q) n).1

theorem advance_drop_two {q : Query} (stable : Feedback.step q = q) {pin : Pin}
    (hit : select q = some pin) : (advance q).2.length + 2 ≤ q.2.length := by
  obtain ⟨w,hw,v,hv,two,gw,gv⟩ :=
    selected_collapses_two stable (select_sound hit) (List.mem_singleton_self pin)
  have first : (Feedback.step (appendOne q pin)).2.length + 2 ≤ q.2.length :=
    drop_two (Feedback.keep_sublist (appendOne q pin)) hw hv two gw gv
  have nonempty : (appendOne q pin).2 ≠ [] := by
    intro empty
    exact List.not_mem_nil (empty ▸ hw)
  have later := (close_sublist_step nonempty).length_le
  rw [advance,hit]
  change (Feedback.close (appendOne q pin)).2.length + 2 ≤ q.2.length
  omega

def weight (q : Query) : Nat := 2*q.1.length + 3*q.2.length

theorem advance_weight {q : Query} (stable : Feedback.step q = q) :
    weight (advance q) ≤ weight q := by
  cases hit : select q with
  | none => simp only [advance,hit,le_rfl]
  | some pin =>
    have budget := (Feedback.rounds_geometry (appendOne q pin) q.2.length).2.1
    have drops := advance_drop_two stable hit
    simp only [advance,hit,weight] at drops ⊢
    change (Feedback.close (appendOne q pin)).1.length + (Feedback.close (appendOne q pin)).2.length ≤
      (appendOne q pin).1.length + (appendOne q pin).2.length at budget
    have count : (appendOne q pin).1.length + (appendOne q pin).2.length =
        q.1.length + 1 + q.2.length := by simp [appendOne]
    rw [count] at budget
    change 2*(Feedback.close (appendOne q pin)).1.length + 3*(Feedback.close (appendOne q pin)).2.length ≤
      2*q.1.length + 3*q.2.length
    omega

private theorem held {q : Query} (noneReady : select q = none) (n : Nat) : (advance^[n]) q = q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,advance,noneReady]

theorem settles_by {q : Query} (stable : Feedback.step q = q) (n : Nat)
    (enough : q.2.length / 2 ≤ n) : select ((advance^[n]) q) = none := by
  induction n generalizing q with
  | zero =>
    change select q = none
    cases hit : select q with
    | none => rfl
    | some pin =>
      have drops := advance_drop_two stable hit
      omega
  | succ n ih =>
    cases hit : select q with
    | none => rwa [held hit]
    | some pin =>
      rw [Function.iterate_succ_apply]
      have decrements := advance_drop_two stable hit
      exact ih (advance_stable stable) (by omega)

def close (q : Query) : Query := (advance^[q.2.length / 2]) (Feedback.close q)

theorem close_stops (q : Query) : select (close q) = none := by
  have small : (Feedback.close q).2.length ≤ q.2.length :=
    (Feedback.rounds_geometry q q.2.length).1.length_le
  change select ((advance^[q.2.length / 2]) (Feedback.close q)) = none
  exact settles_by (Feedback.close_fixed q) _ (by omega)

theorem close_unary_fixed (q : Query) : Feedback.step (close q) = close q := by
  have stable (n : Nat) : Feedback.step ((advance^[n]) (Feedback.close q)) = (advance^[n]) (Feedback.close q) := by
    induction n with
    | zero => exact Feedback.close_fixed q
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact advance_stable ih
  exact stable _

theorem close_exact (q : Query) : Models (close q) ↔ Models q := by
  have preserves (n : Nat) : Models ((advance^[n]) (Feedback.close q)) ↔ Models q := by
    induction n with
    | zero => exact Feedback.close_exact q
    | succ n ih => rw [Function.iterate_succ_apply',advance_exact,ih]
  exact preserves _

def solve (q : Query) : Option Bool := WedgeContraction.attempt (close q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Models q :=
  (attempt_exact hit).trans (close_exact q)

def solveCNF (q : CNF Nat × Board) : Option Bool := solve (Feedback.fromCNF q)

attribute [local irreducible] solve menusFor in
theorem solveCNF_exact {f : CNF Nat} {pins : Board} {b : Bool} (hit : solveCNF (f,pins) = some b) :
    b = true ↔ ∃ p : Potential, (∀ e ∈ pins,edgeBit p e.1 = e.2) ∧ MenuModel (menusFor f) p := by
  unfold solveCNF at hit
  have meaning := solve_exact (q := Feedback.fromCNF (f,pins)) hit
  dsimp only [Feedback.fromCNF,Models] at meaning
  exact meaning.trans (exists_congr (fun p => and_congr Iff.rfl (cnf_models f p)))

theorem solveCNF_unconditioned {f : CNF Nat} {b : Bool} (hit : solveCNF (f,[]) = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  have nd := List.Nodup.of_map PairBatch.Simple.normalEdge
    ((PairBatch.Simple.simple_exact _).mp (PairBatch.Simple.menusFor_simple f)).2
  rw [solveCNF_exact hit]
  simp only [List.not_mem_nil,false_implies,implies_true,true_and,menuModel_exact]
  rw [exists_comm]
  exact ((exists_congr fun bits => (learn_none nd bits).symm).trans (learnThreeSAT_exact f))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Joint
