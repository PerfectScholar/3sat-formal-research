import ResidualGuardedLayerBankBranchPortVetoBatch

/-! With no binary context, the distinct-support hard table image is
an exact fixed point of the pair merge. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair

open Cslib.Logic.PL Cslib.Complexity DistinctSupports
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 1550000

private theorem missing_name {r c : Clause Nat} (three : r.length = 3) (distinct : (r.map Prod.fst).Nodup)
    (small : c.length ≤ 2) : ∃ l ∈ r,l.1 ∉ c.map Prod.fst := by
  by_contra! all
  have sub : r.map Prod.fst ⊆ c.map Prod.fst := by
    intro x used
    obtain ⟨l,here,rfl⟩ := List.mem_map.mp used
    exact all l here
  have sizes := distinct.length_le_of_subset sub
  simp only [List.length_map,three] at sizes
  omega

private theorem patch_hit (a : Assignment) {r : Clause Nat} {l : Literal Nat} (used : l ∈ r) :
    r.eval (patched a l) = true :=
  (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simp [patched]⟩

private theorem outside_incident (a : Assignment) {l : Literal Nat} {r : Clause Nat}
    (off : l.1 ∉ r.map Prod.fst) : r.eval (patched a l) = r.eval a := by
  apply Clause.eval_congr
  intro t here
  have away : t.1 ≠ l.1 := fun eq => off (eq ▸ List.mem_map_of_mem here)
  exact Function.update_of_ne away ..

theorem empty_pair_blocked {r s : Clause Nat} (three : r.length = 3) (distinct : (r.map Prod.fst).Nodup)
    (right : s = r ∨ ∃ l ∈ s,l.1 ∉ r.map Prod.fst) :
    ripe (inspect (build []) (r,s)) = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  have left : kept (build [],(r,s)) r ≠ [] := by
    exact (show kept (build [],(r,s)) r ≠ [] ∧ kept (build [],(r,s)) s ≠ [] by
      simpa [ripe,inspect,Bool.and_eq_true] using ready).1
  obtain ⟨c,used⟩ := List.exists_mem_of_ne_nil _ left
  obtain ⟨small,sub,rules⟩ := (kept_exact (fun _ h => (List.not_mem_nil h).elim) (r,s) r c).mp used
  obtain ⟨l,inRow,away⟩ := missing_name three distinct small
  let a := patched (falsifier r) l
  have now : r.eval a = true := patch_hit _ inRow
  have still : c.eval a = false := by
    rw [show c.eval a = c.eval (falsifier r) from outside_incident _ away]
    apply (Clause.eval_eq_false_iff ..).mpr
    intro t seen
    exact (Clause.eval_eq_false_iff ..).mp (falsifier_rejects distinct) t (sub seen)
  rcases right with rfl | ⟨k,atS,o⟩
  · exact Bool.false_ne_true (still.symm.trans (rules a ⟨rfl,now,now⟩))
  · let b := patched a k
    have killed : c.eval b = false := (outside_incident a (fun h => by
      obtain ⟨t,seen,eq⟩ := List.mem_map.mp h
      exact o (eq ▸ List.mem_map_of_mem (sub seen)))).trans still
    have once : r.eval b = true := (outside_incident a o).trans now
    exact Bool.false_ne_true (killed.symm.trans (rules b ⟨rfl,once,patch_hit a atS⟩))

theorem distinct_pair_blocked {f : CNF Nat} (shape : DistinctThree f) {p : Pair}
    (left : p.1 ∈ f) (right : p.2 ∈ f) : ripe (inspect (build []) p) = false := by
  rcases p with ⟨r,s⟩
  apply empty_pair_blocked (shape.1 r left).1 (row_nodup shape left)
  by_cases same : s = r
  · exact .inl same
  · apply Or.inr
    by_contra! none
    have incl : support s ⊆ support r := by
      intro x used
      obtain ⟨l,inS,rfl⟩ := support_mem.mp used
      obtain ⟨t,atR,eq⟩ := List.mem_map.mp (none l inS)
      exact support_mem.mpr ⟨t,atR,eq⟩
    have card : (support r).card ≤ (support s).card := by
      rw [(shape.1 r left).2,(shape.1 s right).2]
    exact same (shape.2 s right r left (Finset.eq_of_subset_of_card_le incl card))

theorem batch_fixed {f : CNF Nat} (shape : DistinctThree f) : batch (([],f) : State) = ([],f) := by
  have never : reports (build [],f) = [] := List.eq_nil_iff_forall_not_mem.mpr (fun r used => by
    obtain ⟨p,left,right,rfl,ready⟩ := mem_reports.mp used
    rw [distinct_pair_blocked shape left right] at ready
    exact Bool.false_ne_true ready)
  simp [batch,replace,never,covered]

theorem hard_panel_declines {f : CNF Nat} (shape : DistinctThree f) (nonempty : f ≠ []) :
    combine ([],summaries f) = none := by
  have start : LocalBinary.start f = ([],f) := by
    have off : f.filter LocalBinary.isBinary = [] := List.filter_eq_nil_iff.mpr (fun r used => by
      simp [LocalBinary.isBinary,(shape.1 r used).1])
    have on : f.filter (fun r => !LocalBinary.isBinary r) = f := List.filter_eq_self.mpr (fun r used => by
      simp [LocalBinary.isBinary,(shape.1 r used).1])
    simp [LocalBinary.start,off,on]
  have emptySolves : TwoSAT.solve ([] : CNF Nat) = true := by decide +kernel
  simp [combine,recovers_source shape,run,start,batch_fixed shape,finish,nonempty,emptySolves]

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair
