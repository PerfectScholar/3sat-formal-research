import ResidualColourPaletteBoundaryGateWitnessMinimalPins

/-! An inclusion-minimal literal cover has a private demand per pin. In a
closed catalog those demands expose the width of every remaining conflict. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

def clashes (q : Oracle × Clause Nat) : Bool :=
  q.2.any fun l => q.2.any fun m => conflict (q.1,l,m)

def check (q : Oracle × CNF Nat) : Option Bool :=
  if q.2.contains [] then some false else
    if clashes (q.1,pick q.2) then none else some true

def evaluate (q : Oracle × CNF Nat) : Option Bool := check (q.1,closedCatalog q)

theorem clashes_exact {o : Oracle} {pins : Clause Nat} :
    clashes (o,pins) = true ↔ ∃ l ∈ pins, ∃ m ∈ pins, conflict (o,l,m) = true := by
  simp only [clashes,List.any_eq_true]

theorem pair_compatible {b : CNF Nat} (thin : Binary b) (l m : Lit) :
    conflict (build b,l,m) = false ↔ BinaryClauseMinimum.Model b [l,m] := by
  rw [Bool.eq_false_iff,BinaryClauseMinimum.pair_live]
  exact not_congr (BinaryClauseMinimum.table_exact thin l m.negate)

theorem extend_pins {b : CNF Nat} (thin : Binary b) (live : b.Satisfiable) {pins : Clause Nat}
    (fits : clashes (build b,pins) = false) : BinaryClauseMinimum.Model b pins := by
  have each (l m : Lit) (left : l ∈ pins) (right : m ∈ pins) : BinaryClauseMinimum.Model b [l,m] := by
    apply (pair_compatible thin l m).mp
    apply Bool.eq_false_iff.mpr
    intro bad
    exact Bool.false_ne_true (fits.symm.trans (clashes_exact.mpr ⟨l,left,m,right,bad⟩))
  apply BoundaryStates.extendFromPairTests _ (BinaryCoreSummary.widthTwo_majority b thin)
  intro rows small sub
  rcases rows with _ | ⟨l,_ | ⟨m,tail⟩⟩
  · obtain ⟨a,good⟩ := live
    exact ⟨a,good,fun _ impossible => (List.not_mem_nil impossible).elim⟩
  · have see := sub l List.mem_cons_self
    obtain ⟨a,valid,pinned⟩ := each l l see see
    exact ⟨a,valid,fun x hx => pinned x (List.mem_cons_of_mem _ hx)⟩
  · have none : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small; omega)
    subst tail
    exact each l m (sub l List.mem_cons_self) (sub m (List.mem_cons_of_mem _ List.mem_cons_self))

theorem cover_extends {b rows : CNF Nat} (thin : Binary b) (live : b.Satisfiable)
    {pins : Clause Nat} (cover : covers (rows,pins) = true) (fits : clashes (build b,pins) = false) :
    (b ++ rows).Satisfiable := by
  obtain ⟨a,valid,pinned⟩ := extend_pins thin live fits
  have all : rows.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr => by
    obtain ⟨l,here,inPins⟩ := covers_exact.mp cover r hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,here,pinned l inPins⟩
  exact ⟨a,by simp [CNF.eval_append,valid,all]⟩

theorem private_unhit {pins u v : Clause Nat} {l m : Lit}
    (left : PrivateFor pins l u) (right : PrivateFor pins m v) :
    hit (pins,resolvent ((u,v),l,m)) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨p,inRes,inPins⟩ := hit_exact.mp yes
  rcases mem_resolvent.mp inRes with ⟨here,apart⟩ | ⟨here,apart⟩
  · exact apart (left.2 p here inPins)
  · exact apart (right.2 p here inPins)

theorem private_overflow {o : Oracle} {rows : CNF Nat} {pins u v : Clause Nat} {l m : Lit}
    (closed : learn (o,rows) ⊆ rows) (cover : covers (rows,pins) = true)
    (hu : u ∈ rows) (hv : v ∈ rows) (left : PrivateFor pins l u) (right : PrivateFor pins m v)
    (clash : conflict (o,l,m) = true) : 4 ≤ (resolvent ((u,v),l,m)).length := by
  by_contra! tooShort
  have new : resolvent ((u,v),l,m) ∈ learn (o,rows) :=
    learn_iff.mpr ⟨u,hu,v,hv,l,left.1,m,right.1,clash,by omega,rfl⟩
  obtain ⟨p,here,there⟩ := covers_exact.mp cover _ (closed new)
  exact Bool.false_ne_true ((private_unhit left right).symm.trans (hit_exact.mpr ⟨p,here,there⟩))

theorem found_true {b rows : CNF Nat} (thin : Binary b) (live : b.Satisfiable)
    (answer : check (build b,rows) = some true) : (b ++ rows).Satisfiable := by
  unfold check at answer
  split at answer
  · contradiction
  · rename_i empty
    split at answer
    · contradiction
    · rename_i good
      have noEmpty : [] ∉ rows := fun found => empty (List.contains_iff_mem.mpr found)
      exact cover_extends thin live (pick_covers noEmpty) (Bool.eq_false_iff.mpr good)

theorem found_false {o : Oracle} {rows : CNF Nat} (answer : check (o,rows) = some false) :
    [] ∈ rows := by
  unfold check at answer
  split at answer
  · rename_i yes
    exact List.contains_iff_mem.mp yes
  · split at answer <;> contradiction

theorem no_result {o : Oracle} {rows : CNF Nat} (answer : check (o,rows) = none) :
    [] ∉ rows ∧ clashes (o,pick rows) = true := by
  unfold check at answer
  split at answer
  · contradiction
  · rename_i empty
    split at answer
    · rename_i bad
      exact ⟨fun found => empty (List.contains_iff_mem.mpr found),bad⟩
    · contradiction

theorem evaluate_exact {b rows : CNF Nat} (thin : Binary b) (live : b.Satisfiable) {answer : Bool}
    (answerHit : evaluate (build b,rows) = some answer) :
    answer = true ↔ (b ++ rows).Satisfiable := by
  cases answer with
  | false =>
    have empty := found_false answerHit
    refine iff_of_false (by decide) ?_
    rintro ⟨a,valid⟩
    obtain ⟨base,orig⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans valid)
    have learned := close_entailed thin base orig
    have full : (closedCatalog (build b,rows)).eval a = true := by
      simp [closedCatalog,CNF.eval_append,orig,learned]
    have impossible := (CNF.eval_eq_true_iff ..).mp full [] empty
    exact Bool.false_ne_true impossible
  | true =>
    have ⟨a,all⟩ := found_true thin live answerHit
    refine iff_of_true rfl ⟨a,?_⟩
    obtain ⟨base,body⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans all)
    have original : rows.eval a = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      exact (CNF.eval_eq_true_iff ..).mp body r (List.mem_append_left _ hr)
    simp [CNF.eval_append,base,original]

theorem evaluate_obstruction {q : Oracle × CNF Nat} (answer : evaluate q = none) :
    let rows := closedCatalog q
    let pins := pick rows
    ∃ l ∈ pins, ∃ m ∈ pins, conflict (q.1,l,m) = true ∧
      ∃ u ∈ rows, ∃ v ∈ rows, PrivateFor pins l u ∧ PrivateFor pins m v ∧
        4 ≤ (resolvent ((u,v),l,m)).length := by
  dsimp only
  obtain ⟨noEmpty,blocked⟩ := no_result answer
  obtain ⟨l,hl,m,hm,bad⟩ := clashes_exact.mp blocked
  obtain ⟨u,hu,left⟩ := pick_private noEmpty hl
  obtain ⟨v,hv,right⟩ := pick_private noEmpty hm
  exact ⟨l,hl,m,hm,bad,u,hu,v,hv,left,right,
    private_overflow (close_fixed q) (pick_covers noEmpty) hu hv left right bad⟩

def Unrestricted (o : Oracle) (rows : CNF Nat) : Prop :=
  ∀ u ∈ rows, ∀ v ∈ rows, ∀ l ∈ u, ∀ m ∈ v,
    conflict (o,l,m) = true → resolvent ((u,v),l,m) ∈ rows

theorem unrestricted_pick_compatible {o : Oracle} {rows : CNF Nat}
    (closed : Unrestricted o rows) (nonempty : [] ∉ rows) :
    clashes (o,pick rows) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,hl,m,hm,bad⟩ := clashes_exact.mp yes
  obtain ⟨u,hu,left⟩ := pick_private nonempty hl
  obtain ⟨v,hv,right⟩ := pick_private nonempty hm
  have out := closed u hu v hv l left.1 m right.1 bad
  obtain ⟨p,here,there⟩ := covers_exact.mp (pick_covers nonempty) _ out
  exact Bool.false_ne_true ((private_unhit left right).symm.trans (hit_exact.mpr ⟨p,here,there⟩))

theorem unrestricted_closed_sat {b rows : CNF Nat} (thin : Binary b) (live : b.Satisfiable)
    (closed : Unrestricted (build b) rows) : (b ++ rows).Satisfiable ↔ [] ∉ rows := by
  constructor
  · rintro ⟨a,yes⟩ inside
    have off := (CNF.eval_eq_true_iff ..).mp yes [] (List.mem_append_right _ inside)
    exact Bool.false_ne_true off
  · intro noEmpty
    exact cover_extends thin live (pick_covers noEmpty) (unrestricted_pick_compatible closed noEmpty)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins