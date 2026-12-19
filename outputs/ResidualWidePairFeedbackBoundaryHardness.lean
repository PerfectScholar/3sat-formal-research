import ResidualWidePairFeedbackDirectRoute
import PvsNPNativeBridge

/-! The exactly recognizable four-block inputs still have the full
difficulty of 3-SAT at the surviving backend. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Padding (Gadget Shape)

set_option maxHeartbeats 1200000
attribute [local irreducible] ComputableInPolyTime
attribute [local irreducible] pad Encoding.reduce toEUThreeSAT toPositiveOneInExactThreeSATThree

private abbrev C := encCNF

private def source (g : Gadget) (f : CNF Nat) : CNF Nat :=
  Encoding.reduce g (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))

private theorem source_shape (g : Gadget) (f : CNF Nat) : Shape (source g f) :=
  (Encoding.reduce_shape g (toEUThreeSAT (toPositiveOneInExactThreeSATThree f))).1

def reduce (g : Gadget) (f : CNF Nat) : CNF Nat := pad (source g f)

theorem reduce_poly (g : Gadget) : ComputableInPolyTime (reduce g) C C :=
  pad_poly.comp ((Encoding.reduce_poly g).comp
    (computableInPolyTime_toEUThreeSAT.comp computableInPolyTime_toPositiveOneInExactThreeSATThree))

theorem reduce_sat (g : Gadget) (f : CNF Nat) : (reduce g f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [reduce,pad_sat,source,Encoding.reduce_exact,mem_EUThreeSAT_toEUThreeSAT_iff,
    mem_PositiveOneInExactThreeSAT_toPositiveOneInExactThreeSATThree_iff]

theorem reduce_recognized (g : Gadget) (f : CNF Nat) : recognizes (reduce g f) = true :=
  recognizes_pad (source_shape g f)

theorem reduce_denials_decline (g : Gadget) (f : CNF Nat) {q : Clause Nat} (size : q.length ≤ 2) :
    inspect (ConditionalCapacity.residual (reduce g f) q) = none :=
  pad_all_denials_decline (source_shape g f) size

theorem reduce_feedback_fixed (g : Gadget) (f : CNF Nat) :
    ConditionalCapacity.Feedback.closedFormula (reduce g f) = reduce g f :=
  pad_closedFormula (source_shape g f)

theorem reduce_hits_prior (g : Gadget) (f : CNF Nat) (k cap : Nat) :
    decideCNF k cap (reduce g f) = TwoWideBinaryClosure.Prior.decideCNF k cap (reduce g f) := by
  unfold decideCNF
  exact ite_eq_left (reduce_recognized g f)

attribute [local irreducible] reduce

def ImageSAT : Set (CNF Nat) := {f | recognizes f = true ∧ f.Satisfiable}

theorem reduction (g : Gadget) : PolyTimeReducible C C ThreeSAT ImageSAT :=
  ⟨reduce g,reduce_poly g,fun f => ⟨fun yes => ⟨reduce_recognized g f,(reduce_sat g f).mpr yes⟩,
    fun yes => (reduce_sat g f).mp yes.2⟩⟩

theorem language_hard : NPHard C ImageSAT := by
  obtain ⟨g⟩ := Padding.gadget_exists
  exact ThreeSAT_npHard.trans (reduction g)

def recover (f : CNF Nat) : CNF Nat := if recognizes f then f else [[]]

theorem recover_poly : ComputableInPolyTime recover C C :=
  recognizes_poly.ite id' (const [[]])

theorem recover_exact (f : CNF Nat) : recover f ∈ ThreeSAT ↔ f ∈ ImageSAT := by
  change _ ↔ recognizes f = true ∧ f.Satisfiable
  cases hit : recognizes f with
  | false => simp [recover,hit,ThreeSAT,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil]
  | true =>
    obtain ⟨shape,eq⟩ := (recognizes_exact f).mp hit
    have linear : HornPair.LinearThree f := eq.symm ▸ (pad_shape shape).1
    rw [recover,ite_eq_left hit]
    change ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable) ↔ true = true ∧ f.Satisfiable
    exact ⟨fun yes => ⟨rfl,yes.2⟩,fun yes => ⟨fun r hr => (linear.1 r hr).1.le,yes.2⟩⟩

theorem language_complete : NPComplete C ImageSAT := by
  have back : PolyTimeReducible C C ImageSAT ThreeSAT :=
    ⟨recover,recover_poly,fun f => (recover_exact f).symm⟩
  exact ⟨back.mem_NP ThreeSAT_npComplete.1,language_hard⟩

theorem prior_sound_on_images {g : Gadget} {f : CNF Nat} {k cap : Nat} {answer : Bool}
    (hit : TwoWideBinaryClosure.Prior.decideCNF k cap (reduce g f) = some answer) :
    answer = true ↔ f ∈ ThreeSAT :=
  (TwoWideBinaryClosure.Prior.decideCNF_exact hit).trans (reduce_sat g f)

theorem P_eq_NP_if_prior_covers_sat (g : Gadget) (k cap : Nat)
    (covers : ∀ f ∈ ThreeSAT,TwoWideBinaryClosure.Prior.decideCNF k cap (reduce g f) = some true)
    {A : Type} (enc : A ↪ List Bool) : P enc = NP enc := by
  let reply (f : CNF Nat) := TwoWideBinaryClosure.Prior.decideCNF k cap (reduce g f)
  let recognizesSAT (f : CNF Nat) : Bool := reply f == some true
  have native : ComputableInPolyTime recognizesSAT C encBool :=
    beq ((TwoWideBinaryClosure.Prior.decideCNF_poly k cap).comp (reduce_poly g)) (const (some true))
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider recognizesSAT native _ enc
  intro f
  change (reply f == some true) = true ↔ f ∈ ThreeSAT
  rw [beq_iff_eq]
  exact ⟨fun yes => (prior_sound_on_images yes).mp rfl,covers f⟩

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding

