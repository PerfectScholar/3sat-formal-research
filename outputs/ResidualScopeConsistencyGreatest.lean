import ResidualScopeConsistency

/-! Fixed families persist under every deletion that requires missing support. -/
namespace CanonicalResidual.ScopeConsistency

open SameScopeTrim (Table)

def Subtable (a b : Table) : Prop := a.1 = b.1 ∧ a.2 ⊆ b.2

abbrev Below : Tables → Tables → Prop := List.Forall₂ Subtable

private theorem below_refl (ts : Tables) : Below ts ts :=
  List.forall₂_same.mpr (fun _ _ => ⟨rfl,fun _ h => h⟩)

private theorem below_trans {as bs cs : Tables} (ab : Below as bs) (bc : Below bs cs) : Below as cs := by
  induction ab generalizing cs with
  | nil => cases bc; exact List.Forall₂.nil
  | cons first _ ih =>
    cases bc with
    | cons second tail =>
      exact List.Forall₂.cons ⟨first.1.trans second.1,fun _ h => second.2 (first.2 h)⟩ (ih tail)

theorem aligned_left {as bs : Tables} (h : Below as bs) {b : Table} (seen : b ∈ bs) :
    ∃ a ∈ as, Subtable a b := by
  induction h with
  | nil => simp at seen
  | @cons a c as cs atHead _ ih =>
    rcases List.mem_cons.mp seen with rfl | tail
    · exact ⟨a,List.mem_cons_self,atHead⟩
    · obtain ⟨t,used,rel⟩ := ih tail
      exact ⟨t,List.mem_cons_of_mem _ used,rel⟩

private theorem retain_mono {as bs : Tables} (h : Below as bs) {a b : Table} (rel : Subtable a b) :
    Subtable (retain as a) (retain bs b) := by
  refine ⟨rel.1,fun w used => ?_⟩
  obtain ⟨present,good⟩ := List.mem_filter.mp used
  refine List.mem_filter.mpr ⟨rel.2 present,(supported_exact ..).mpr ?_⟩
  intro u hu
  obtain ⟨t,ht,matched⟩ := aligned_left h hu
  obtain ⟨z,hz,agree⟩ := (supported_exact ..).mp good t ht
  refine ⟨z,matched.2 hz,?_⟩
  simpa only [agrees,rel.1,matched.1] using agree

theorem step_monotone {as bs : Tables} (h : Below as bs) : Below (step as) (step bs) := by
  have mapRelated {xs ys : Tables} (same : Below xs ys) :
      Below (xs.map (retain as)) (ys.map (retain bs)) := by
    induction same with
    | nil => exact List.Forall₂.nil
    | cons rel _ ih => exact List.Forall₂.cons (retain_mono h rel) ih
  exact mapRelated h

theorem step_below (ts : Tables) : Below (step ts) ts := by
  have deletes (us : Tables) : Below (us.map (retain ts)) us := by
    induction us with
    | nil => exact List.Forall₂.nil
    | cons t us ih => exact List.Forall₂.cons ⟨rfl,List.filter_sublist.subset⟩ ih
  exact deletes ts

theorem close_below (ts : Tables) : Below (close ts) ts := by
  have descent (n : Nat) : Below ((step^[n]) ts) ts := by
    induction n with
    | zero => exact below_refl ts
    | succ n ih => rw [Function.iterate_succ_apply']; exact below_trans (step_below _) ih
  exact descent _

theorem deletion_preserves_fixed {w ts next : Tables} (stable : step w = w) (found : Below w ts)
    (lawful : Below (step ts) next) : Below w next := by
  have inherited := step_monotone found
  rw [stable] at inherited
  exact below_trans inherited lawful

theorem close_greatest {w ts : Tables} (fixed : step w = w) : Below w (close ts) ↔ Below w ts := by
  refine ⟨fun h => below_trans h (close_below ts),fun h => ?_⟩
  have kept (n : Nat) : Below w ((step^[n]) ts) := by
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact deletion_preserves_fixed fixed ih (below_refl _)
  exact kept _

end CanonicalResidual.ScopeConsistency
