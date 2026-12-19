import ResidualHornPairSaturation
import DistinctSupports

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL DistinctSupports

def LinearThree (f : CNF Nat) : Prop :=
  (∀ r ∈ f, r.length = 3 ∧ (support r).card = 3) ∧
    ∀ r ∈ f, ∀ q ∈ f, r ≠ q → ((support r) ∩ (support q)).card ≤ 1

private theorem retained_filter {q : Clause Nat} {v : Nat} {b : Bool} (no : (v,b) ∉ q) :
    (q.filter (· ≠ (v,!b))) = q.filter (fun l => decide (l.1 ≠ v)) := by
  apply List.filter_congr
  rintro ⟨w,bit⟩ present
  by_cases eq : w = v
  · subst w
    have neq : bit ≠ b := fun same => no (same ▸ present)
    cases bit <;> cases b <;> simp_all
  · simp [eq]

private theorem restrict_view {f : CNF Nat} {r : Clause Nat} {v : Nat} {b : Bool}
    (hit : r ∈ f.restrict v b) :
    ∃ q ∈ f, r = q.filter (fun l => decide (l.1 ≠ v)) := by
  obtain ⟨q,hq,no,rfl⟩ := CNF.mem_restrict.mp hit
  exact ⟨q,hq,retained_filter no⟩

theorem restrictList_view {f : CNF Nat} {r : Clause Nat} {pins : List (Literal Nat)}
    (hit : r ∈ f.restrictList pins) :
    ∃ q ∈ f, r = q.filter (fun l => decide (l.1 ∉ (pins.map Prod.fst).toFinset)) := by
  induction pins generalizing f with
  | nil => exact ⟨r,hit,by simp⟩
  | cons p ps ih =>
    obtain ⟨mid,hm,e⟩ := ih (f := f.restrict p.1 p.2) hit
    obtain ⟨q,hq,rfl⟩ := restrict_view hm
    refine ⟨q,hq,?_⟩
    rw [e,List.filter_filter]
    apply List.filter_congr
    intro l _
    by_cases first : l.1 = p.1 <;> by_cases rest : l.1 ∈ (ps.map Prod.fst).toFinset <;>
      simp [first,rest]

theorem row_width (r : Clause Nat) (s : Finset Nat) :
    (support r \ s).card ≤ (r.filter (fun l => decide (l.1 ∉ s))).length := by
  have sub : support r \ s ⊆ support (r.filter (fun l => decide (l.1 ∉ s))) := by
    intro v h
    obtain ⟨hv,miss⟩ := Finset.mem_sdiff.mp h
    obtain ⟨l,hl,same⟩ := support_mem.mp hv
    exact support_mem.mpr ⟨l,List.mem_filter.mpr ⟨hl,decide_eq_true (same.symm ▸ miss)⟩,same⟩
  have le := (Finset.card_le_card sub).trans (List.toFinset_card_le
    ((r.filter (fun l => decide (l.1 ∉ s))).map Prod.fst))
  simpa only [List.length_map] using le

theorem pins_pair (u v : Nat) (a b : Bool) :
    ([(u,a),(v,b)].map Prod.fst).toFinset = ({u,v} : Finset Nat) := by
  ext x
  simp

private theorem two_pins_no_empty {f : CNF Nat} (shape : LinearThree f) (u v : Nat) (a b : Bool) :
    [] ∉ (f.restrict u a).restrict v b := by
  intro hit
  obtain ⟨r,hr,e⟩ := restrictList_view (pins := [(u,a),(v,b)]) hit
  rw [pins_pair] at e
  have bound := row_width r {u,v}
  rw [← e,List.length_nil] at bound
  have split := Finset.card_sdiff_add_card_inter (support r) ({u,v} : Finset Nat)
  have small : (support r ∩ {u,v}).card ≤ 2 :=
    (Finset.card_le_card Finset.inter_subset_right).trans (card_pair u v)
  have full := (shape.1 r hr).2
  omega

private theorem scope_of_unit {r : Clause Nat} {s : Finset Nat} {l : Literal Nat}
    (filtered : [l] = r.filter (fun x => decide (x.1 ∉ s))) :
    support r ⊆ insert l.1 s := by
  intro v hv
  by_cases pinned : v ∈ s
  · exact Finset.mem_insert_of_mem pinned
  · obtain ⟨x,hx,same⟩ := support_mem.mp hv
    have used : x ∈ r.filter (fun x => decide (x.1 ∉ s)) :=
      List.mem_filter.mpr ⟨hx,decide_eq_true (same.symm ▸ pinned)⟩
    rw [← filtered] at used
    exact Finset.mem_insert.mpr (Or.inl (same.symm.trans (congrArg Prod.fst (List.mem_singleton.mp used))))

private theorem after_unit_wide {f : CNF Nat} (shape : LinearThree f)
    (u v : Nat) (a b : Bool) {l : Literal Nat}
    (unit : [l] ∈ (f.restrict u a).restrict v b) :
    ∀ q ∈ ((f.restrict u a).restrict v b).restrict l.1 l.2, 2 ≤ q.length := by
  obtain ⟨r,hr,fromUnit⟩ := restrictList_view (pins := [(u,a),(v,b)]) unit
  rw [pins_pair] at fromUnit
  have scope : support r = ({l.1,u,v} : Finset Nat) := by
    apply Finset.eq_of_subset_of_card_le (scope_of_unit fromUnit)
    rw [(shape.1 r hr).2]
    exact (Finset.card_insert_le l.1 {u,v}).trans
      (Nat.add_le_add_right (card_pair u v) 1)
  intro q hq
  obtain ⟨mid,hm,no,e⟩ := CNF.mem_restrict.mp hq
  obtain ⟨other,ho,fromMid⟩ := restrictList_view (pins := [(u,a),(v,b)]) hm
  rw [pins_pair] at fromMid
  have apart : other ≠ r := by
    intro eq
    subst other
    have same : mid = [l] := fromMid.trans fromUnit.symm
    exact no (by simp [same])
  have final : q = other.filter (fun x => decide (x.1 ∉ ({l.1,u,v} : Finset Nat))) := by
    rw [← e,retained_filter no,fromMid,List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases one : x.1 = l.1 <;> by_cases two : x.1 = u <;> by_cases three : x.1 = v <;>
      simp [one,two,three]
  have rem := row_width other ({l.1,u,v} : Finset Nat)
  rw [← final] at rem
  have meet := shape.2 other ho r hr apart
  rw [scope] at meet
  have split := Finset.card_sdiff_add_card_inter (support other) ({l.1,u,v} : Finset Nat)
  have full := (shape.1 other ho).2
  omega

theorem scans_two_pins_false {f : CNF Nat} (shape : LinearThree f) (u v : Nat) (a b : Bool) :
    Probe.scan 0 ((f.restrict u a).restrict v b) = false := by
  cases h : Probe.scan 0 ((f.restrict u a).restrict v b) with
  | false => rfl
  | true =>
    have trace := Probe.scan_trace 0 _ h
    exfalso
    cases trace with
    | empty hit => exact two_pins_no_empty shape u v a b hit
    | unit l unit rest =>
      have wide := after_unit_wide shape u v a b unit
      cases rest with
      | empty hit =>
        have bad := wide [] hit
        simp at bad
      | unit p hit _ =>
        have bad := wide [p] hit
        simp at bad

theorem linear_detects_false {f : CNF Nat} (shape : LinearThree f) (e : ParityReach.Edge) :
    detects f e = false := by
  unfold detects badPhase
  rw [scans_two_pins_false shape]
  rfl

theorem linear_evidence_empty {f : CNF Nat} (shape : LinearThree f) : evidence f = [] :=
  List.filter_eq_nil_iff.mpr fun e _ => by simp [linear_detects_false shape e]

theorem linear_fixed {f : CNF Nat} (shape : LinearThree f) : run f = f := by
  have none := linear_evidence_empty shape
  have stays (n : Nat) (b : Bool) : (next^[n] (f,b)).1 = f := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply,next_of_empty none]
      exact ih true
  exact stays _ _

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.scans_two_pins_false
#print axioms CanonicalResidual.HornPair.linear_fixed
