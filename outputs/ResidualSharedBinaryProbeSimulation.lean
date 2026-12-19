import ResidualSharedBinaryProbeClosure

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin Cofactor
open GuardComponents (Block Query splitRows)
open GuardImplicationTable (build)
open GuardedPrivateEnvelope (PrivateBinary assume assume_width pins_exact mustRows unavoidable_exact)
open ParallelBinaryPivotPackets (SplitRow)

set_option maxHeartbeats 520000
set_option maxRecDepth 24000

def CoversRows (b : Block) (f : CNF Nat) : Prop :=
  ∀ r ∈ b,∃ s ∈ f,s ⊆ r.1 ++ r.2

theorem split_covers (q : Query) : CoversRows (splitRows q) q.1 := by
  intro r used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  refine ⟨s,hs,fun l seen => ?_⟩
  cases bit : q.2.contains l.1
  · refine List.mem_append_right _ (List.mem_filter.mpr ⟨seen,?_⟩)
    simp only [bit,Bool.not_false]
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨seen,bit⟩)

theorem swap_covers {b : Block} {f : CNF Nat} (covers : CoversRows b f) :
    CoversRows (DualGuardedEnvelope.swapRows b) f := by
  intro r used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  obtain ⟨c,hc,sub⟩ := covers s hs
  refine ⟨c,hc,fun l hl => ?_⟩
  exact List.mem_append.mpr (List.mem_append.mp (sub hl)).symm

private theorem inherited {f g : CNF Nat} (sub : f ⊆ g) {a : Assignment}
    (model : g.eval a = true) : f.eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr (fun r used => (CNF.eval_eq_true_iff ..).mp model r (sub used))

private theorem assumed_subset {f g : CNF Nat} (sub : f ⊆ g) (c : Clause Nat) :
    assume f c ⊆ assume g c := by
  intro r used
  exact (List.mem_append.mp used).elim (List.mem_append_left g)
    (fun h => List.mem_append_right (AffineCertificate.assumptions c) (sub h))

theorem prepared_models_must {b : Block} {f g left : CNF Nat} {c : Clause Nat}
    (covers : CoversRows b f) (hidden : PrivateBinary b)
    (thin : Thin g) (leftThin : Thin left) (hasLeft : left ⊆ g)
    {a : Assignment} (yes : (prepared f g c).eval a = true) :
    (mustRows (build (assume left c)) b).eval a = true := by
  have prep : (assume g c).eval a = true ∧ (retained (build (assume g c)) f).eval a = true := by
    simpa only [prepared,CNF.eval_append,Bool.and_eq_true_iff] using yes
  obtain ⟨_,kept⟩ := prep
  apply (CNF.eval_eq_true_iff ..).mpr
  intro t ht
  obtain ⟨r,listed,rfl⟩ := List.mem_map.mp ht
  obtain ⟨on,active⟩ := List.mem_filter.mp listed
  obtain ⟨s,source,parts⟩ := covers r on
  let o := build (assume g c)
  have intoTail : trim o s ⊆ r.2 := by
    intro l used
    obtain ⟨hs,can⟩ := trim_member.mp used
    rcases List.mem_append.mp (parts hs) with head | tail
    · obtain ⟨x,fit,value⟩ := (pins_exact (assume_width thin c) [l]).mp can
      have off := (unavoidable_exact (assume_width leftThin c) r.1).mp active x
        (inherited (assumed_subset hasLeft c) fit)
      have on_ := (Clause.eval_eq_true_iff ..).mpr ⟨l,head,value _ (by simp)⟩
      exact False.elim (Bool.noConfusion (off.symm.trans on_))
    · exact tail
  have tiny : (trim o s).length ≤ 2 :=
    ((List.nodup_dedup _).length_le_of_subset intoTail).trans (hidden r on)
  have emitted : trim o s ∈ retained o f :=
    List.mem_filter.mpr ⟨List.mem_map_of_mem source,by simp [tiny]⟩
  obtain ⟨l,found,truth⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp kept _ emitted)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,intoTail found,truth⟩

theorem refutes_imply_rejects {b : Block} {f g : CNF Nat} {k : DualGuardedEnvelope.Banks} {c : Clause Nat}
    (covers : CoversRows b f) (hidden : PrivateBinary b) (thin : Thin g)
    (left : Thin k.1) (right : Thin k.2) (haveLeft : k.1 ⊆ g) (haveRight : k.2 ⊆ g)
    (refuted : DualGuardedEnvelope.refutes b k c = true) : rejects f g c = true := by
  rw [rejects,Bool.not_eq_true',Bool.eq_false_iff]
  intro ok
  obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff (prepared f g c)).mp ok).2
  have prep : (assume g c).eval a = true ∧ (retained (build (assume g c)) f).eval a = true := by
    simpa only [prepared,CNF.eval_append,Bool.and_eq_true_iff] using model
  have initial : (AffineCertificate.assumptions c).eval a = true ∧ g.eval a = true := by
    simpa only [assume,CNF.eval_append,Bool.and_eq_true_iff] using prep.1
  have side := inherited haveRight initial.2
  have tail := prepared_models_must covers hidden thin left haveLeft model
  have width : Thin (k.2 ++ mustRows (build (assume k.1 c)) b) := by
    intro r used
    rcases List.mem_append.mp used with h | h
    · exact right r h
    · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp h
      exact hidden row (List.mem_filter.mp hr).1
  have yes := (TwoSAT.solve_eq_true_iff _).mpr
    ⟨width,⟨a,by simp [CNF.eval_append,side,tail]⟩⟩
  simp [DualGuardedEnvelope.refutes,yes] at refuted

theorem pools_in_catalogue {q : Query} (liveCut : q.2 ⊆ q.1.vars) :
    (DualGuardedEnvelope.pools q).1 ⊆ pool q.1 ∧ (DualGuardedEnvelope.pools q).2 ⊆ pool q.1 := by
  constructor
  · intro r used
    obtain ⟨thin,support⟩ := (BinaryCoreSummary.catalog_spec q.2 r).mp used
    exact (BinaryCoreSummary.catalog_spec _ _).mpr
      ⟨thin,fun l hit => CNF.mem_distinctVars.mpr (liveCut (support l hit))⟩
  · intro r used
    obtain ⟨thin,support⟩ := (BinaryCoreSummary.catalog_spec (AffineCoordinatePackets.privateNames q.1 q.2) r).mp used
    exact (BinaryCoreSummary.catalog_spec _ _).mpr
      ⟨thin,fun l hit => (List.mem_filter.mp (support l hit)).1⟩

private theorem captures_learn {f catalogue : CNF Nat} {b : Block} {k : DualGuardedEnvelope.Banks}
    (covers : CoversRows b f) (hidden : PrivateBinary b) (poolSub : catalogue ⊆ pool f)
    (aWidth : Thin k.1) (bWidth : Thin k.2) (aSub : k.1 ⊆ close f) (bSub : k.2 ⊆ close f) :
    DualGuardedEnvelope.learn b catalogue k ⊆ close f := by
  intro r used
  obtain ⟨inPool,yes⟩ := List.mem_filter.mp used
  rcases Bool.or_eq_true_iff.mp yes with prior | new
  · exact aSub (List.contains_iff_mem.mp prior)
  · exact at_fixed (poolSub inPool)
      (refutes_imply_rejects covers hidden (rounds_width f _) aWidth bWidth aSub bSub new)

theorem captures_dual_rounds {q : Query} (liveCut : q.2 ⊆ q.1.vars)
    (hidden : PrivateBinary (splitRows q)) (front : PrivateBinary (DualGuardedEnvelope.swapRows (splitRows q)))
    (n : Nat) :
    (DualGuardedEnvelope.rounds q n).1 ⊆ close q.1 ∧
      (DualGuardedEnvelope.rounds q n).2 ⊆ close q.1 := by
  have scope := pools_in_catalogue liveCut
  induction n with
  | zero => exact ⟨List.nil_subset _,List.nil_subset _⟩
  | succ n ih =>
    have width := DualGuardedEnvelope.rounds_width q n
    unfold DualGuardedEnvelope.rounds
    rw [Function.iterate_succ_apply']
    exact ⟨captures_learn (split_covers q) hidden scope.1 width.1 width.2 ih.1 ih.2,
      captures_learn (k := (DualGuardedEnvelope.rounds q n).swap)
        (swap_covers (split_covers q)) front scope.2 width.2 width.1 ih.2 ih.1⟩

theorem captures_dual_closure {q : Query} (liveCut : q.2 ⊆ q.1.vars)
    (hidden : PrivateBinary (splitRows q)) (front : PrivateBinary (DualGuardedEnvelope.swapRows (splitRows q))) :
    (DualGuardedEnvelope.close q).1 ⊆ close q.1 ∧
      (DualGuardedEnvelope.close q).2 ⊆ close q.1 :=
  captures_dual_rounds liveCut hidden front (DualGuardedEnvelope.size (DualGuardedEnvelope.pools q))

theorem simulates_dual_contradiction {q : Query} (liveCut : q.2 ⊆ q.1.vars)
    (hidden : PrivateBinary (splitRows q)) (front : PrivateBinary (DualGuardedEnvelope.swapRows (splitRows q)))
    (dead : DualGuardedEnvelope.dead (DualGuardedEnvelope.close q) = true) :
    run q.1 = some false := by
  have capture := captures_dual_closure liveCut hidden front
  have width := DualGuardedEnvelope.rounds_width q (DualGuardedEnvelope.size (DualGuardedEnvelope.pools q))
  have failure : TwoSAT.solve (close q.1) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    obtain ⟨a,model⟩ := ((TwoSAT.solve_eq_true_iff _).mp yes).2
    have l : TwoSAT.solve (DualGuardedEnvelope.close q).1 = true := (TwoSAT.solve_eq_true_iff _).mpr ⟨width.1,⟨a,inherited capture.1 model⟩⟩
    have r : TwoSAT.solve (DualGuardedEnvelope.close q).2 = true := (TwoSAT.solve_eq_true_iff _).mpr ⟨width.2,⟨a,inherited capture.2 model⟩⟩
    simp [DualGuardedEnvelope.dead,l,r] at dead
  simp [run,failure]

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure
