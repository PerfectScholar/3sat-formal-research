import ResidualAffinePhaseMaskThreeDenialKeys
import ResidualAffinePhaseMaskSafeDenialSweep
import ResidualAffinePhaseMaskCollectiveDenialSolve

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)
open AffineClauseVolume (deny deny_exact Satisfiable)
open AffineRelativeBasis (holds_append)

def Removable (F : Equations) (c : Row) (f : CNF Nat) : Prop := HasCover (deny c ++ F) f

def remove (F : Equations) (c : Row) (others : CNF Nat) : Bool := detects (deny c ++ F,others)

theorem remove_exact {F : Equations} {c : Row} {f : CNF Nat}
    (scope : ∀ d ∈ f, SharedAffineDenialReplay.Covers F d) :
    remove F c f = true ↔ Removable F c f := by
  apply detects_exact
  intro r hr l hl
  obtain ⟨e,he,loc⟩ := XORSAT.mem_labels.mp (scope r hr l hl)
  exact XORSAT.mem_labels.mpr ⟨e,List.mem_append_right _ he,loc⟩

theorem remove_mono {F : Equations} (c : Row) (small large : CNF Nat)
    (scope : ∀ d ∈ large, SharedAffineDenialReplay.Covers F d)
    (sub : small ⊆ large) (hit : remove F c small = true) : remove F c large = true :=
  (remove_exact scope).mpr (hasCover_mono sub ((remove_exact (fun d used => scope d (sub used))).mp hit))

theorem removable_sound {F : Equations} {c : Row} {f : CNF Nat} (can : Removable F c f)
    (a : Assignment) (base : F.Holds a) (yes : f.eval a = true) : c.eval a = true := by
  rcases can with oneOrTwo | ⟨d,hd,e,he,g,hg,all⟩
  · exact CollectiveDenial.removable_exact oneOrTwo a base yes
  · apply Bool.eq_true_of_not_eq_false
    intro failure
    have inside := (holds_append ..).mpr ⟨(deny_exact ..).mpr failure,base⟩
    have trueRows := (CNF.eval_eq_true_iff ..).mp yes
    rcases all a inside with h | h | h
    · exact Bool.false_ne_true (h.symm.trans (trueRows d hd))
    · exact Bool.false_ne_true (h.symm.trans (trueRows e he))
    · exact Bool.false_ne_true (h.symm.trans (trueRows g hg))

def contract (q : Query) : Query := (q.1,SafeSweep.run (remove (SeedBinary.extend q)) [] q.2)

theorem contract_sublist (q : Query) : (contract q).2.Sublist q.2 := SafeSweep.sublist ..

private theorem ordinary (q : Query) (r : Row) (hr : r ∈ ([] : CNF Nat) ++ q.2) :
    SharedAffineDenialReplay.Covers (SeedBinary.extend q) r :=
  fun l hl => SeedBinary.ordinary_named (by simpa using hr) hl

theorem contract_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (contract q) a ↔ AffineUnitPropagation.Holds q a := by
  have law (base : q.1.Holds a) := SafeSweep.exact_eval (test := remove (SeedBinary.extend q)) a
    (fun c f scope hit yes => removable_sound ((remove_exact (F := SeedBinary.extend q) scope).mp hit)
      a ((SeedBinary.extend_holds ..).mpr base) yes) (ordinary q)
  exact ⟨fun ⟨base,body⟩ => ⟨base,(law base).mp body⟩,fun ⟨base,body⟩ => ⟨base,(law base).mpr body⟩⟩

def Stable (F : Equations) (f : CNF Nat) : Prop :=
  ∀ before c after, f = before ++ c::after → ¬ Removable F c (before ++ after)

theorem hasCover_equiv {F G : Equations} (same : ∀ a : Assignment, F.Holds a ↔ G.Holds a) (rows : CNF Nat) :
    HasCover F rows ↔ HasCover G rows := by
  have triple (c d e : Row) : CoverThree F c d e ↔ CoverThree G c d e :=
    ⟨fun h a model => h a ((same a).mpr model),fun h a model => h a ((same a).mp model)⟩
  simp only [HasCover,CollectiveDenial.hasCover_equiv same rows,triple]

private theorem extend_remove (q : Query) (c : Row) (rows : CNF Nat) :
    Removable (SeedBinary.extend q) c rows ↔ Removable q.1 c rows := by
  apply hasCover_equiv
  intro a
  rw [holds_append,holds_append,SeedBinary.extend_holds]

theorem contract_stable (q : Query) : Stable q.1 (contract q).2 := by
  intro before c after splitAt witness
  have every : (before ++ after) ⊆ q.2 := by
    intro d hd
    apply (contract_sublist q).subset
    rw [splitAt]
    simp only [List.mem_append,List.mem_cons] at hd ⊢
    tauto
  have named d hd := ordinary q d (every hd)
  have failed := SafeSweep.survivor (test := remove (SeedBinary.extend q))
    (remove_mono (F := SeedBinary.extend q)) (ordinary q) splitAt
  exact failed ((remove_exact named).mpr ((extend_remove q c _).mpr witness))

theorem contract_fixed_iff (q : Query) : contract q = q ↔ Stable q.1 q.2 := by
  constructor
  · intro same
    simpa only [same] using contract_stable q
  · intro stable
    have same := SafeSweep.fixed (test := remove (SeedBinary.extend q))
      (remove_mono (F := SeedBinary.extend q)) (ordinary q) (fun before c after eq hit => by
        have named (d : Row) (hd : d ∈ ([] : CNF Nat) ++ before ++ after) :
            SharedAffineDenialReplay.Covers (SeedBinary.extend q) d := by
          apply ordinary q d
          rw [eq]
          simp only [List.nil_append,List.mem_append,List.mem_cons] at hd ⊢
          tauto
        exact stable before c after eq ((extend_remove q c _).mp (by
          simpa using (remove_exact named).mp hit)))
    exact Prod.ext rfl same

theorem contract_idempotent (q : Query) : contract (contract q) = contract q :=
  (contract_fixed_iff _).mpr (contract_stable q)

def prepare (q : Query) : Query :=
  contract (Feedback.close (CollectiveDenial.prepare (contract q)))

theorem prepare_exact (q : Query) (a : Assignment) :
    AffineUnitPropagation.Holds (prepare q) a ↔ AffineUnitPropagation.Holds q a :=
  (contract_exact _ a).trans ((Feedback.close_exact _ a).trans
    ((CollectiveDenial.prepare_exact _ a).trans (contract_exact q a)))

def solve (q : Query) : Option Bool :=
  (DenialAntichain.attempt (prepare q)).orElse (fun _ => CollectiveDenial.solve q)

theorem solve_exact {q : Query} {b : Bool} (hit : solve q = some b) : b = true ↔ Satisfiable q := by
  cases read : DenialAntichain.attempt (prepare q) with
  | none => exact CollectiveDenial.solve_exact (by simpa [solve,read] using hit)
  | some answer =>
    have same : answer = b := by simpa [solve,read] using hit
    subst b
    exact (DenialAntichain.attempt_exact read).trans (exists_congr (prepare_exact q))

theorem solve_retains {q : Query} {b : Bool} (prior : CollectiveDenial.solve q = some b) : solve q = some b := by
  cases found : solve q with
  | none =>
    unfold solve at found
    cases reading : DenialAntichain.attempt (prepare q) <;> simp [reading,prior] at found
  | some a =>
    have same : a = true ↔ b = true := (solve_exact found).trans (CollectiveDenial.solve_exact prior).symm
    cases a <;> cases b <;> simp_all

def solveCNF (f : CNF Nat) : Option Bool := solve (MinimumClause.ofCNF f)

theorem solveCNF_exact {f : CNF Nat} {b : Bool} (hit : solveCNF f = some b) : b = true ↔ f.Satisfiable :=
  (solve_exact hit).trans (exists_congr (MinimumClause.ofCNF_exact f))

def tryMask (p : Probe) : Option Bool := solve (compileMixed p)

theorem tryMask_exact {p : Probe} {b : Bool} (hit : tryMask p = some b) : b = true ↔ HasMask p :=
  (solve_exact hit).trans (compileMixed_exact p)

def prune (p : Probe) : Query :=
  if tryMask p == some true then pinState p.1 p.2.1 (!p.2.2) else p.1

theorem prune_sat (p : Probe) : Satisfiable (prune p) ↔ Satisfiable p.1 := by
  unfold prune
  split
  · rename_i checked
    exact hasMask_prune ((tryMask_exact (beq_iff_eq.mp checked)).mp rfl)
  · rfl

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ThreeDenial
