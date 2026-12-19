import ResidualSeedAutarkyCompactScan

namespace CanonicalResidual.SeedAutarky.Compact

open Cslib.Logic.PL Cslib.Complexity
open AutarkyWidth (rail)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain

set_option maxHeartbeats 2000000

abbrev binaryFrame (f : CNF Nat) : CNF Nat := ImplicationCover.base (compile f)

private theorem base_pays {f : CNF Nat} {r : Clause Nat} (row : r ∈ f)
    {l w : Lit} (picked : l ∈ r) (only : (r.filter (· != l)) = [w])
    {c : Nat → Bool} (model : (binaryFrame f).eval c = true)
    (on : c (rail l.negate) = true) : c (rail w) = true := by
  have demandRow : demand r l ∈ compile f :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,row,List.mem_map_of_mem picked⟩)
  have low : demand r l ∈ binaryFrame f := List.mem_filter.mpr
    ⟨demandRow,decide_eq_true (by simp [demand,only])⟩
  obtain ⟨other,ho,apart,yes⟩ := (demand_eval c r l).mp ((CNF.eval_eq_true_iff ..).mp model _ low) on
  have onlyChoice : other ∈ r.filter (· != l) := List.mem_filter.mpr ⟨ho,by simp [apart]⟩
  rw [only] at onlyChoice
  exact List.mem_singleton.mp onlyChoice ▸ yes

theorem binary_guard {f : CNF Nat} {x t : Lit}
    (first : [x,t] ∈ f) (second : [x,t.negate] ∈ f) (distinct : x.1 ≠ t.1) {c : Nat → Bool}
    (model : (binaryFrame f).eval c = true) : c (rail x.negate) = false := by
  apply Bool.eq_false_iff.mpr
  intro active
  have xt : x ≠ t := fun h => distinct (congrArg Prod.fst h)
  have xtn : x ≠ t.negate := by
    intro h
    have same : x.1 = t.negate.1 := congrArg Prod.fst h
    exact distinct same
  have a : c (rail t) = true :=
    base_pays first (by simp) (by simp [Ne.symm xt]) model active
  have b : c (rail t.negate) = true :=
    base_pays second (by simp) (by simp [Ne.symm xtn]) model active
  have live : t.1 ∈ f.vars := CNF.mem_vars.mpr ⟨_,first,t.2,by simp⟩
  have mutexRow : mutex t.1 ∈ binaryFrame f := List.mem_filter.mpr
    ⟨List.mem_append_left _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr live)),rfl⟩
  have check := (mutex_eval c t.1).mp ((CNF.eval_eq_true_iff ..).mp model _ mutexRow)
  rcases t with ⟨v,s⟩
  cases s
  · exact check ⟨b,a⟩
  · exact check ⟨a,b⟩

theorem guarded_bridge_paid {f : CNF Nat} {x p q : Lit}
    (pay : [p,q] ∈ f) (pq : p ≠ q)
    (guarded : ∀ c : Nat → Bool, (binaryFrame f).eval c = true → c (rail x.negate) = false)
    {l : Lit} (inside : l ∈ [x,p,q]) {c : Nat → Bool}
    (model : (binaryFrame f).eval c = true) : (demand [x,p,q] l).eval c = true := by
  apply (demand_eval ..).mpr
  intro on
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl
  · exact (Bool.false_ne_true ((guarded c model).symm.trans on)).elim
  · exact ⟨q,by simp,Ne.symm pq,base_pays pay (by simp) (by simp [Ne.symm pq]) model on⟩
  · exact ⟨p,by simp,pq,base_pays pay (by simp) (by simp [pq]) model on⟩

/-- A bridge paid by one side is removed in the first implication sweep when
the other side cannot activate its outstanding demand. -/
theorem guarded_bridge_deleted {f : CNF Nat} {x p q : Lit}
    (pay : [p,q] ∈ f) (xp : x ≠ p) (xq : x ≠ q) (pq : p ≠ q)
    (guarded : ∀ c : Nat → Bool, (binaryFrame f).eval c = true → c (rail x.negate) = false)
    {l : Lit} (inside : l ∈ [x,p,q]) :
    ClauseMinimum.reduceRow (GuardImplicationTable.build (binaryFrame f)) (demand [x,p,q] l) = none := by
  have wide : (demand [x,p,q] l).length = 3 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    have px := Ne.symm xp
    have qx := Ne.symm xq
    have qp := Ne.symm pq
    rcases inside with rfl | rfl | rfl <;> simp_all [demand]
  have cannot : ImplicationCover.falsifiable (GuardImplicationTable.build (binaryFrame f))
      (demand [x,p,q] l) = false := by
    apply Bool.eq_false_iff.mpr
    intro possible
    obtain ⟨c,model,missed⟩ := (ImplicationCover.falsifiable_exact
      (ImplicationCover.base_width _) _).mp possible
    exact Bool.false_ne_true (missed.symm.trans (guarded_bridge_paid pay pq guarded inside model))
  simp [ClauseMinimum.reduceRow,wide,cannot]

#print axioms binary_guard
#print axioms guarded_bridge_paid
#print axioms guarded_bridge_deleted

end CanonicalResidual.SeedAutarky.Compact
