import ResidualPairedNAEProjectionBarrier
import ResidualHornPairAllDepthFixtures
import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityExpandedSurvival

/-! Wire gadgets ensure that every variable is met by two disjoint local pairs. -/
namespace CanonicalResidual.NAE.PairedPivot

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
  (shared_names_force_same_support)

set_option maxHeartbeats 1300000
set_option maxRecDepth 15000

def Twice (es : Hypergraph) : Prop :=
  ∀ v ∈ es.biUnion id,∃ e ∈ es,∃ q ∈ es,e ≠ q ∧ v ∈ e ∧ v ∈ q

theorem twice_obstructs {es : Hypergraph} (size : ThreeUniform es) (linear : LargeUnions es 2)
    (twice : Twice es) : ∀ v ∈ es.biUnion id,TwoDisjointAt es v := by
  intro v hv
  obtain ⟨e,he,q,hq,different,ve,vq⟩ := twice v hv
  refine ⟨e,he,q,hq,ve,vq,Finset.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨aside,xe⟩ := Finset.mem_erase.mp hx
  have xq := (Finset.mem_erase.mp hy).2
  exact different (shared_names_force_same_support size linear he hq aside xe ve xq vq)

private theorem rename_twice {es : Hypergraph} (twice : Twice es) {g : Nat → Nat}
    (inj : Function.Injective g) : Twice (renameEdges es g) := by
  intro v hv
  obtain ⟨r,hr,seen⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp seen
  obtain ⟨e,he,p,hp,distinct,xe,xp⟩ := twice x (Finset.mem_biUnion.mpr ⟨q,hq,hx⟩)
  have different : e.image g ≠ p.image g := by
    intro same
    apply distinct
    ext z
    have test (s : Finset Nat) : g z ∈ s.image g ↔ z ∈ s := by simp [Finset.mem_image,inj.eq_iff]
    rw [← test e,← test p,same]
  exact ⟨e.image g,Finset.mem_image.mpr ⟨e,he,rfl⟩,p.image g,Finset.mem_image.mpr ⟨p,hp,rfl⟩,
    different,Finset.mem_image_of_mem _ xe,Finset.mem_image_of_mem _ xp⟩

theorem wired_twice {limit : Nat} (g : EqualityGadget limit) (f : CNF Nat)
    (degree : Twice (g.core.erase g.deleted)) (port : g.portB ∈ (g.core.erase g.deleted).biUnion id) :
    Twice (edgesOf (wiredRows g f)) := by
  intro v hv
  have found : ∃ w ∈ wires f,v ∈ (edgesOf (wireRows g w)).biUnion id := by
    obtain ⟨r,hr,inRow⟩ := mem_row_vertices.mp hv
    rcases List.mem_append.mp hr with base | extra
    · obtain ⟨p,hp,rfl⟩ := mem_baseRows.mp base
      obtain ⟨i,lo,hi,rfl⟩ := slot_mem_index (List.mem_toFinset.mpr inRow)
      let j := i - 3*p.2
      have small : j < 3 := by omega
      have index : 3*p.2+j = i := by omega
      let w : Wire := (3*p.2+j,(p.1.getD j (0,false)).1)
      refine ⟨w,wire_slot hp j small,?_⟩
      obtain ⟨e,he,terminal⟩ := Finset.mem_biUnion.mp port
      have equal : placedName g w g.portB = slotName i := by simp [placed_B,w,index]
      have member : e.image (placedName g w) ∈ edgesOf (wireRows g w) := by
        rw [wireRows,edgesOf_rename,g.represents]
        exact Finset.mem_image.mpr ⟨e,he,rfl⟩
      exact Finset.mem_biUnion.mpr ⟨_,member,equal ▸ Finset.mem_image_of_mem _ terminal⟩
    · obtain ⟨w,hw,listed⟩ := List.mem_flatMap.mp extra
      exact ⟨w,hw,mem_row_vertices.mpr ⟨r,listed,inRow⟩⟩
  obtain ⟨w,hw,occurs⟩ := found
  have localTwice : Twice (edgesOf (wireRows g w)) := by
    rw [wireRows,edgesOf_rename,g.represents]
    exact rename_twice degree (placed_injective g w)
  obtain ⟨e,he,q,hq,diff,ev,qv⟩ := localTwice v occurs
  have included : edgesOf (wireRows g w) ⊆ edgesOf (wiredRows g f) := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := mem_edgesOf.mp ht
    exact mem_edgesOf.mpr ⟨r,List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,hw,hr⟩),rfl⟩
  exact ⟨e,included he,q,included hq,diff,ev,qv⟩

private def removed : Finset Nat := {1,2,3}

private def punctured : Hypergraph := fanoEdges.erase removed

private theorem punctured_coloring : Coloring punctured (fun v => decide (3 < v)) := by
  unfold Coloring Mixed
  decide +kernel

def fanoWire : EqualityGadget 2 where
  core := fanoEdges
  deleted := removed
  portA := 1
  portB := 2
  rows := fanoTriples.tail
  present := by decide +kernel
  portA_mem := by decide +kernel
  portB_mem := by decide +kernel
  apart := by decide
  uniform := fano_uniform
  expands := fano_expands_two
  uncolorable := fano_not_colored
  colorable := ⟨fun v => decide (3 < v),punctured_coloring⟩
  represents := by decide +kernel
  rowShape := by decide +kernel

private theorem twice_of_rows {es : Hypergraph}
    (repeatAt : ∀ e ∈ es,∀ v ∈ e,∃ q ∈ es,q ≠ e ∧ v ∈ q) : Twice es := by
  intro v hv
  obtain ⟨e,he,localV⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨q,hq,distinct,also⟩ := repeatAt e he v localV
  exact ⟨e,he,q,hq,distinct.symm,localV,also⟩

theorem fano_min_degree_two : Twice fanoEdges := twice_of_rows (by decide +kernel)

theorem punctured_min_degree_two : Twice punctured := twice_of_rows (by decide +kernel)

private theorem port_active : fanoWire.portB ∈ (fanoWire.core.erase fanoWire.deleted).biUnion id := by
  decide +kernel

private theorem punctured_uniform : ThreeUniform punctured :=
  fun e he => fano_uniform e (Finset.mem_erase.mp he).2

private theorem punctured_expands : LargeUnions punctured 2 :=
  fun t inside => fano_expands_two t (inside.trans (Finset.erase_subset ..))

private theorem punctured_sat : (encode punctured).Satisfiable :=
  ⟨_,eval_encode.mpr punctured_coloring⟩

private theorem punctured_nonempty : encode punctured ≠ [] := by
  have used : row {1,4,5} true ∈ encode punctured := mem_encode.mpr ⟨_,by decide +kernel,true,rfl⟩
  intro empty
  simp [empty] at used

private noncomputable def pad (f : CNF Nat) : CNF Nat :=
  if f.isEmpty then (encode punctured).dedup else f.dedup

private theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  cases f with
  | nil =>
    exact iff_of_true ((SemanticSupport.PairComponents.Barrier.dedup_sat _).mpr punctured_sat) ⟨fun _ => false,rfl⟩
  | cons r rs => exact SemanticSupport.PairComponents.Barrier.dedup_sat _

private theorem pad_nonempty (f : CNF Nat) : pad f ≠ [] := by
  cases f with
  | nil =>
    obtain ⟨r,used⟩ := List.exists_mem_of_ne_nil _ punctured_nonempty
    have survives : r ∈ pad [] := List.mem_dedup.mpr used
    intro empty
    simp [empty] at survives
  | cons r rs =>
    have survives : r ∈ pad (r::rs) := List.mem_dedup.mpr List.mem_cons_self
    intro empty
    simp [empty] at survives

private theorem pad_poly : ComputableInPolyTime pad encCNF encCNF :=
  (listIsEmpty' BatchBinary.encRow).ite (const ((encode punctured).dedup)) AutarkyProfile.uniqueRows_poly

noncomputable def compileDeclined (f : CNF Nat) : CNF Nat := pad (compileFixed (cap := 0) fanoWire f)

theorem compileDeclined_poly : ComputableInPolyTime compileDeclined encCNF encCNF :=
  pad_poly.comp (compileFixed_poly fanoWire)

theorem compileDeclined_correct (f : CNF Nat) :
    (compileDeclined f).Satisfiable ↔ f ∈ PositiveOneInExactThreeSAT :=
  (pad_sat _).trans (compileFixed_correct fanoWire f)

private theorem compile_shape (f : CNF Nat) :
    ∃ es : Hypergraph,Paired (compileDeclined f) es ∧ ThreeUniform es ∧
      LargeUnions es 2 ∧ Twice es ∧ (compileDeclined f).Nodup := by
  let g := compileFixed (cap := 0) fanoWire f
  cases empty : g.isEmpty with
  | true =>
    have pads : compileDeclined f = (encode punctured).dedup := by
      change (if g.isEmpty then (encode punctured).dedup else g.dedup) = _
      simp [empty]
    rw [pads]
    exact ⟨punctured,(encode_paired punctured).dedup,punctured_uniform,punctured_expands,
      punctured_min_degree_two,List.nodup_dedup _⟩
  | false =>
    have pads : compileDeclined f = g.dedup := by
      change (if g.isEmpty then (encode punctured).dedup else g.dedup) = _
      simp [empty]
    have props : ∃ es : Hypergraph,Paired g es ∧ ThreeUniform es ∧ LargeUnions es 2 ∧ Twice es := by
      dsimp only [g]
      unfold compileFixed
      split
      · let source := f.flatMap NAEEUThreeSAT.clause
        have shape := fun r hr => wiredRows_shape fanoWire source (r := r) hr
        exact ⟨edgesOf (wiredRows fanoWire source),rows_paired (fun r hr => (shape r hr).2),
          uniform_of_rows shape,wired_expands fanoWire source,
          wired_twice fanoWire source punctured_min_degree_two port_active⟩
      · exact ⟨fanoEdges,encode_paired _,fano_uniform,fano_expands_two,fano_min_degree_two⟩
    obtain ⟨es,paired,size,linear,twice⟩ := props
    rw [pads]
    exact ⟨es,paired.dedup,size,linear,twice,List.nodup_dedup _⟩

theorem compileDeclined_shape (f : CNF Nat) :
    (∀ r ∈ compileDeclined f,r.length = 3) ∧ BinaryCoverProfile.solve (compileDeclined f) = none := by
  obtain ⟨es,paired,size,linear,twice,unique⟩ := compile_shape f
  exact ⟨fun r hr => (uniform_of_paired paired size r hr).1,
    combined_declines paired size unique (pad_nonempty _) (twice_obstructs size linear twice)⟩

abbrev DeclinedThree := {f : CNF Nat // (∀ r ∈ f,r.length = 3) ∧ BinaryCoverProfile.solve f = none}

def encDeclined : DeclinedThree ↪ List Bool := (Function.Embedding.subtype _).trans encCNF

def DeclinedSAT : Set DeclinedThree := {f | f.val.Satisfiable}

theorem declined_npComplete : NPComplete encDeclined DeclinedSAT := by
  let target (f : CNF Nat) : DeclinedThree := ⟨compileDeclined f,compileDeclined_shape f⟩
  have forward : PolyTimeReducible encCNF encDeclined PositiveOneInExactThreeSAT DeclinedSAT :=
    ⟨target,compileDeclined_poly.of_enc_eq (fun _ => rfl),fun f => (compileDeclined_correct f).symm⟩
  have forget : ComputableInPolyTime (fun f : DeclinedThree => f.val) encDeclined encCNF := by
    obtain ⟨_,_,machine⟩ := (id' : ComputableInPolyTime id encCNF encCNF).exists_degree
    exact (machine.restrict _).computableInPolyTime
  have back : PolyTimeReducible encDeclined encCNF DeclinedSAT ThreeSAT :=
    ⟨Subtype.val,forget,fun f => ⟨fun h => ⟨fun r hr => (f.property.1 r hr).le,h⟩,And.right⟩⟩
  exact ⟨PolyTimeReducible.mem_NP back ThreeSAT_npComplete.1,PositiveOneInExactThreeSAT_npComplete.2.trans forward⟩

theorem P_eq_NP_of_declined_solver (ask : DeclinedThree → Bool)
    (native : ComputableInPolyTime ask encDeclined encBool)
    (correct : ∀ f, ask f = true ↔ f ∈ DeclinedSAT)
    {I : Type} (encoding : I ↪ List Bool) : P encoding = NP encoding :=
  declined_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨ask,native,fun f => (correct f).symm⟩) encoding

theorem fano_combined_declines : BinaryCoverProfile.solve fano = none ∧ ¬ fano.Satisfiable := by
  have paired : Paired fano fanoEdges :=
    rows_paired (rs := fanoTriples) (by decide +kernel)
  exact ⟨combined_declines paired fano_uniform (by decide +kernel) (by decide +kernel)
    (twice_obstructs fano_uniform fano_expands_two fano_min_degree_two),
    ProjectionWidth.RelativeBorder.ClauseRefutation.fano_unsatisfiable⟩

end CanonicalResidual.NAE.PairedPivot
