import ResidualScopeGuardWitnessPropagationPrivateSplitJoint
import ResidualNAESparseExistence

/-! For every fixed support budget, the joint-learning stall class remains NP-hard. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions)
open DistinctSupports (support)

set_option maxHeartbeats 1000000

private theorem map_support (xs : List Nat) (bit : Bool) : support (xs.map (·,bit)) = xs.toFinset := by
  simp [support,List.map_map,Function.comp_def]

private theorem covers_rows (rs : NAE.Rows) : Covers (NAE.encodeRows rs) (NAE.edgesOf rs) := by
  intro r used
  obtain ⟨xs,hx,hr⟩ := List.mem_flatMap.mp used
  simp only [NAE.signs,List.mem_cons,List.not_mem_nil,or_false] at hr
  have checks (bit : Bool) : support (xs.map (·,bit)) ∈ NAE.edgesOf rs ∧
      ∃ b : Bool, ∀ l ∈ xs.map (·,bit), l.2 = b := by
    refine ⟨NAE.mem_edgesOf.mpr ⟨xs,hx,(map_support xs bit).symm⟩,bit,?_⟩
    intro l hl
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    rfl
  rcases hr with rfl | rfl
  · exact checks true
  · exact checks false

private theorem covers_encode (es : Hypergraph) : Covers (NAE.encode es) es := by
  intro r used
  obtain ⟨e,he,bit,rfl⟩ := NAE.mem_encode.mp used
  refine ⟨?_,bit,?_⟩
  · simpa [NAE.row,map_support] using he
  · rintro ⟨v,s⟩ used
    exact (NAE.mem_row.mp used).2

private theorem visible_inj : Function.Injective visible := by
  intro v w eq
  unfold visible at eq
  omega

private theorem support_relabel (r : Clause Nat) : support (r.relabel visible) = (support r).image visible := by
  ext v
  simp [support,Clause.relabel,Function.comp_def,List.mem_map,Finset.mem_image]

theorem covers_relabel {f : CNF Nat} {es : Hypergraph} (covers : Covers f es) :
    Covers (f.relabel visible) (NAE.renameEdges es visible) := by
  intro r used
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp used
  obtain ⟨member,bits⟩ := covers c hc
  refine ⟨support_relabel c ▸ Finset.mem_image_of_mem _ member,?_⟩
  obtain ⟨b,same⟩ := bits
  refine ⟨b,?_⟩
  intro l hl
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
  exact same p hp

private theorem distinct_of_cover {f : CNF Nat} {es : Hypergraph} (covers : Covers f es)
    (uniform : ThreeUniform es) (width : ∀ r ∈ f, r.length = 3) : DistinctThree f := by
  intro r used
  have len := width r used
  refine ⟨len,?_⟩
  have h : (support r).card = (r.map Prod.fst).length := by
    simpa only [List.length_map,len] using uniform _ (covers r used).1
  change ((r.map Prod.fst : List Nat) : Multiset Nat).Nodup
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp h

theorem compiler_expansion {cap : Nat} (g : NAE.EqualityGadget (cap+2)) (f : CNF Nat) :
    ∃ es : Hypergraph, Covers (NAE.compileFixed g f) es ∧ ThreeUniform es ∧ LargeUnions es cap := by
  unfold NAE.compileFixed
  split
  · let rows := NAE.wiredRows g (f.flatMap NAEEUThreeSAT.clause)
    exact ⟨NAE.edgesOf rows,covers_rows rows,NAE.uniform_of_rows (fun _ => NAE.wiredRows_shape g _),
      fun t sub live count => NAE.wired_expands g _ t sub live (by omega)⟩
  · exact ⟨g.core,covers_encode g.core,g.uniform,fun t sub live count => g.expands t sub live (by omega)⟩

def JointStall (cap : Nat) (p : Obligations.Input) : Prop :=
  ∃ f : CNF Nat, p = encode f ∧ DistinctThree f ∧
    ∀ frame, Learns cap (f.relabel visible) frame → ∀ a, frame.eval a = true

theorem encode_joint_stall {cap : Nat} {f : CNF Nat} {es : Hypergraph} (covers : Covers f es)
    (uniform : ThreeUniform es) (expands : LargeUnions es cap) (width : ∀ r ∈ f, r.length = 3) :
    JointStall cap (encode f) := by
  refine ⟨f,rfl,distinct_of_cover covers uniform width,?_⟩
  intro frame trace a
  exact no_learned_refutation (covers_relabel covers) (NAE.rename_uniform uniform visible_inj)
    (NAE.rename_expands expands visible_inj) trace a

noncomputable def reduce {cap : Nat} (g : NAE.EqualityGadget (cap+2)) (f : CNF Nat) : Obligations.Input :=
  encode (NAE.compileFixed g f)

theorem reduce_poly {cap : Nat} (g : NAE.EqualityGadget (cap+2)) :
    ComputableInPolyTime (reduce g) encCNF Signals.encInput := encode_poly.comp (NAE.compileFixed_poly g)

theorem reduce_stall {cap : Nat} (g : NAE.EqualityGadget (cap+2)) (f : CNF Nat) : JointStall cap (reduce g f) := by
  obtain ⟨es,covers,uniform,expands⟩ := compiler_expansion g f
  exact encode_joint_stall covers uniform expands (NAE.compileFixed_shape g f).1

theorem reduce_sat {cap : Nat} (g : NAE.EqualityGadget (cap+2)) (f : CNF Nat) :
    (reduce g f).1.Satisfiable ↔ f ∈ PositiveOneInExactThreeSAT :=
  (encode_sat _).trans (NAE.compileFixed_correct g f)

def JointStallSAT (cap : Nat) : Set Obligations.Input := {p | JointStall cap p ∧ p.1.Satisfiable}

theorem reduce_positive {cap : Nat} (g : NAE.EqualityGadget (cap+2)) :
    PolyTimeReducible encCNF Signals.encInput PositiveOneInExactThreeSAT (JointStallSAT cap) :=
  ⟨reduce g,reduce_poly g,fun f =>
    ⟨fun h => ⟨reduce_stall g f,(reduce_sat g f).mpr h⟩,fun h => (reduce_sat g f).mp h.2⟩⟩

theorem jointStall_npHard (cap : Nat) : NPHard Signals.encInput (JointStallSAT cap) := by
  obtain ⟨_,uniform,expands,no⟩ := NAE.SparseConstruction.exists_expanding_uncolorable (cap+2)
  obtain ⟨g⟩ := NAE.exists_equalityGadget uniform expands no
  exact PositiveOneInExactThreeSAT_npComplete.2.trans (reduce_positive g)

theorem P_eq_NP_if_jointStall_decided (cap : Nat) (decider : Obligations.Input → Bool)
    (native : ComputableInPolyTime decider Signals.encInput encBool)
    (exactOn : ∀ p, JointStall cap p → (decider p = true ↔ p.1.Satisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  obtain ⟨_,uniform,expands,no⟩ := NAE.SparseConstruction.exists_expanding_uncolorable (cap+2)
  obtain ⟨g⟩ := NAE.exists_equalityGadget uniform expands no
  have fast : PositiveOneInExactThreeSAT ∈ P encCNF := by
    refine mem_P.mpr ⟨decider ∘ reduce g,native.comp (reduce_poly g),fun f => ?_⟩
    exact ((exactOn (reduce g f) (reduce_stall g f)).trans (reduce_sat g f)).symm
  exact PositiveOneInExactThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint
