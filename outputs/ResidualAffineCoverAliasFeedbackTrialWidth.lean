import ResidualAffineCoverAliasFeedbackProofWidth
import ResidualAffineCoverAliasContactFeedbackShort

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.FeedbackWidth
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

private theorem guarded_restrict {input : Fact Nat → Prop} {pins : Clause Nat} (small : pins.length ≤ 3)
    (active : Clause Nat) (listed : active ⊆ pins) {f : CNF Nat}
    (source : ∀ r ∈ f,r.length ≤ 3 ∧ Proof input (guarded pins (clauseFact r))) :
    ∀ r ∈ f.restrictList active,r.length ≤ 3 ∧ Proof input (guarded pins (clauseFact r)) := by
  induction active generalizing f with
  | nil => exact source
  | cons p ps ih =>
    apply ih (fun _ h => listed (List.mem_cons_of_mem _ h))
    intro r hr
    obtain ⟨q,hq,miss,rfl⟩ := CNF.mem_restrict.mp hr
    obtain ⟨narrow,earlier⟩ := source q hq
    have cap := (List.length_filter_le (fun x : Literal Nat => decide (x ≠ (p.1,!p.2))) q).trans narrow
    refine ⟨cap,infer_guard small ((clause_width _).trans cap)
      [clauseFact q] (by change 1 ≤ 4; decide) ?_ ?_⟩
    · intro x where_
      obtain rfl : x = clauseFact q := by simpa using where_
      exact earlier
    · intro a values known
      have same : a p.1 = p.2 := values p (listed List.mem_cons_self)
      change Clause.eval a _ = true
      rw [Clause.eval_filter_ne_neg a miss,Function.update_eq_self_iff.mpr same.symm]
      exact known _ List.mem_cons_self

def restoreFact (t : Backbone.Table) (x : Nat) : Fact Nat where
  scope := {x,(Backbone.lookup (t,x)).2.1}
  holds a := a x = Backbone.restore t a x
  equalOn {a b} same := by
    have first : a x = b x := same _ (by simp)
    have second : a (Backbone.lookup (t,x)).2.1 = b (Backbone.lookup (t,x)).2.1 := same _ (by simp)
    unfold Backbone.restore
    rcases data : Backbone.lookup (t,x) with ⟨const,⟨representative,sign⟩⟩
    rw [data] at second
    cases const <;> simp [Literal.eval,first,second]

private theorem restore_scope (t : Backbone.Table) (x : Nat) : (restoreFact t x).scope.card ≤ 2 := by
  change ({x,(Backbone.lookup (t,x)).2.1} : Finset Nat).card ≤ 2
  exact (Finset.card_insert_le ..).trans (by simp)

private theorem restore_derivation {input : Fact Nat → Prop} {pins : Clause Nat}
    (small : pins.length ≤ 3) {g : CNF Nat}
    (earlier : ∀ r ∈ g,Proof input (guarded pins (clauseFact r))) (x : Nat) :
    Proof input (guarded pins (restoreFact (table g) x)) := by
  refine binary_consequence small ((restore_scope _ _).trans (by decide))
    (f := SourceTorso.binaryRows g)
    (fun _ hr => (SourceTorso.mem_binary.mp hr).2)
    (fun r hr => earlier r (SourceTorso.mem_binary.mp hr).1) ?_
  intro a model
  have exactRestore := Backbone.restore_model (fun _ hr => (SourceTorso.mem_binary.mp hr).2)
    (ordered g) model
  exact (congrFun exactRestore x).symm

theorem quotient_derivation {input : Fact Nat → Prop} {pins : Clause Nat}
    (small : pins.length ≤ 3) {g : CNF Nat}
    (earlier : ∀ r ∈ g,r.length ≤ 3 ∧ Proof input (guarded pins (clauseFact r))) :
    ∀ r ∈ quotient g,r.length ≤ 3 ∧ Proof input (guarded pins (clauseFact r)) := by
  intro r found
  have fits := quotient_width (fun c hc => (earlier c hc).1) r found
  obtain ⟨visible,clean⟩ := List.mem_filter.mp found
  obtain ⟨c,present,written⟩ := List.mem_filterMap.mp visible
  have readback (a : Nat → Bool) : r.eval a = c.eval (Backbone.restore (table g) a) := by
    have unique : Backbone.rewrite (table g,[c]) = [r] := by
      simp [Backbone.rewrite,written,clean]
    have identity := Backbone.rewrite_exact (table g) [c] a
    rw [unique] at identity
    simpa [CNF.eval_cons] using identity
  obtain ⟨cap,parent⟩ := earlier c present
  let items := clauseFact c :: c.map fun l => restoreFact (table g) l.1
  have bounded : items.length ≤ 4 := by simp [items]; omega
  refine ⟨fits,infer_guard small ((clause_width _).trans fits) items bounded ?_ ?_⟩
  · intro p listed
    rcases List.mem_cons.mp listed with rfl | other
    · exact parent
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp other
      exact restore_derivation small (fun s hs => (earlier s hs).2) l.1
  · intro a _ known
    change r.eval a = true
    rw [readback]
    have kept : c.eval a = true := known _ List.mem_cons_self
    obtain ⟨l,hl,lit⟩ := (Clause.eval_eq_true_iff ..).mp kept
    have eq : a l.1 = Backbone.restore (table g) a l.1 :=
      known _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hl))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,eq.symm.trans lit⟩

private theorem closed_derivation {input : Fact Nat → Prop} {pins : Clause Nat} (small : pins.length ≤ 3)
    (g : CNF Nat) (earlier : ∀ r ∈ g,r.length ≤ 3 ∧ Proof input (guarded pins (clauseFact r))) :
    ∀ r ∈ LinearFuel.close g,r.length ≤ 3 ∧ Proof input (guarded pins (clauseFact r)) := by
  rw [LinearFuel.close,(rounds g _).2]
  generalize LinearFuel.quota g = n
  induction n with
  | zero => exact earlier
  | succ k ih => rw [Function.iterate_succ_apply']; exact quotient_derivation small ih

theorem trial_derives_guarded_empty {input : Fact Nat → Prop} {q : Query}
    (small : q.2.length ≤ 3) (earlier : ∀ r ∈ q.1,r.length ≤ 3 ∧ Proof input (guarded q.2 (clauseFact r)))
    (hit : trial q = true) : Proof input (guarded q.2 (clauseFact [])) := by
  let g := LinearFuel.close (q.1.restrictList q.2)
  have retained := closed_derivation small _ (guarded_restrict small q.2 (fun _ h => h) earlier)
  have short : ∀ r ∈ SourceTorso.binaryRows g,r.length ≤ 2 := fun _ hr => (SourceTorso.mem_binary.mp hr).2
  refine binary_consequence small (by decide : (clauseFact ([] : Clause Nat)).scope.card ≤ 3)
    (f := SourceTorso.binaryRows g) short (fun r hr => (retained r (SourceTorso.mem_binary.mp hr).1).2) ?_
  intro a model
  have yes : TwoSAT.solve (SourceTorso.binaryRows g) = true := (TwoSAT.solve_eq_true_iff _).mpr ⟨short,a,model⟩
  change (!TwoSAT.solve (SourceTorso.binaryRows g)) = true at hit
  rw [yes] at hit
  contradiction

theorem trial_denial_width {input : Fact Nat → Prop} {q : Query} (small : q.2.length ≤ 3)
    (earlier : ∀ r ∈ q.1,r.length ≤ 3 ∧ Proof input (clauseFact r))
    (hit : trial q = true) : Proof input (clauseFact (q.2.map Std.Sat.Literal.negate)) := by
  have before (r : Clause Nat) (hr : r ∈ q.1) :
      r.length ≤ 3 ∧ Proof input (guarded q.2 (clauseFact r)) := by
    obtain ⟨narrow,proof⟩ := earlier r hr
    exact ⟨narrow,weaken_with_guards small ((clause_width _).trans narrow) proof⟩
  let contradiction := guarded q.2 (clauseFact [])
  have no := trial_derives_guarded_empty small before hit
  have fits := (clause_width (q.2.map Std.Sat.Literal.negate)).trans
    (by simpa only [List.length_map] using (small.trans (by decide : 3 ≤ 6)))
  refine .infer [contradiction] (by change 1 ≤ 4; decide) fits ?_ ?_
  · intro p here
    obtain rfl : p = contradiction := by simpa using here
    exact no
  · intro a derived
    by_contra wrong
    have withPins : Agrees q.2 a := by
      intro l hl
      by_contra opposite
      apply wrong
      apply (Clause.eval_eq_true_iff ..).mpr
      refine ⟨l.negate,List.mem_map_of_mem hl,?_⟩
      rcases l with ⟨x,b⟩
      cases b <;> cases value : a x <;> simp_all [Std.Sat.Literal.negate]
    have impossible := derived contradiction List.mem_cons_self withPins
    change Clause.eval a [] = true at impossible
    simp at impossible

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.QuietCofactor.ThreePin.ConnectedProbe.Enumeration.Feedback
