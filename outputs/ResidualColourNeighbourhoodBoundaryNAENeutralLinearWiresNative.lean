import ResidualColourNeighbourhoodBoundaryNAENeutralLinearWiresFixed
import ResidualColourNeighbourhoodBoundaryNAENeutralWiresVerifier
import ResidualColourNeighbourhoodBoundaryNAENeutralWireQuotientControls
import ResidualUniqueAutarky

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket

set_option maxRecDepth 19000
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N

private theorem cell_poly (k : Nat) : ComputableInPolyTime (fun v => atCell v k) N N := by
  refine (binary_add' (binary_mul' (const 16) id') (const (16+k))).of_enc_eq ?_
  intro v
  simp [atCell,Nat.add_assoc]

private theorem block_poly (site : Nat → Site)
    (left : ComputableInPolyTime (fun v => (site v).left) N N)
    (right : ComputableInPolyTime (fun v => (site v).right) N N)
    (trigger : ComputableInPolyTime (fun v => (site v).trigger) N N)
    (start : ComputableInPolyTime (fun v => (site v).start) N N) :
    ComputableInPolyTime (fun v => block (site v)) N C := by
  let input := fst N L
  let literal := snd N L
  let k := literal.fst'
  let later := binary_add' (start.comp input) (binary_sub' k (const 2))
  let index := (beq k (const 0)).ite (left.comp input)
    ((beq k (const 1)).ite (right.comp input) later)
  let sign := (beq k (const 2)).ite (bool_not.comp literal.snd') literal.snd'
  have rename : ComputableInPolyTime
      (fun p : Nat × Lit => SignedPropagationSubstitution.rename (labeling (site p.1)) p.2)
      (encPair N L) L := by
    refine (index.prod sign).of_enc_eq ?_
    intro p
    by_cases flip : p.2.1 = 2 <;>
      simp [SignedPropagationSubstitution.rename,SignedPropagationSubstitution.signedValue,
        labeling,address,flip,beq_iff_eq]
  let ctx := fst (encPair N R) L
  have row : ComputableInPolyTime
      (fun p : Nat × Row => p.2.map (SignedPropagationSubstitution.rename (labeling (site p.1))))
      (encPair N R) R :=
    mapWithInput (f := fun (p : Nat × Row) l => SignedPropagationSubstitution.rename (labeling (site p.1)) l)
      (snd N R) (rename.comp (ctx.fst'.prod (snd (encPair N R) L)))
  have tail : ComputableInPolyTime (fun v => body (site v)) N C :=
    mapWithInput (f := fun v r => r.map (SignedPropagationSubstitution.rename (labeling (site v))))
      (const (encOut := C) template) row
  have head : ComputableInPolyTime (fun v => gate (site v)) N R :=
    cons' (left.prod (const true))
      (cons' (start.prod (const true)) (cons' (trigger.prod (const true)) (const [])))
  exact cons' head tail

private theorem forward_poly : ComputableInPolyTime (fun v => block (forward v)) N C :=
  block_poly forward (const 0) (const 1) (cell_poly 0) (cell_poly 2)

private theorem backward_poly : ComputableInPolyTime (fun v => block (backward v)) N C :=
  block_poly backward (cell_poly 0) (cell_poly 1) (const 1) (cell_poly 7)

private theorem flatten_fan (ns : List Nat) :
    (ns.flatMap fan).flatMap block = ns.flatMap (fun v => block (forward v) ++ block (backward v)) := by
  induction ns with
  | nil => rfl
  | cons v ns ih => simp [fan,List.append_assoc,ih]

theorem wired_poly : ComputableInPolyTime wired C C := by
  have pair := listAppend' forward_poly backward_poly
  have shell := flatMapWithInput (f := fun (_ : Formula) v => block (forward v) ++ block (backward v))
    (CNF.computableInPolyTime_distinctVars N) (pair.comp (snd C N))
  have head := const (encIn := C) (encOut := C) (block header)
  refine (listAppend' (CNF.computableInPolyTime_relabel (cell_poly 0)) (listAppend' head shell)).of_enc_eq ?_
  intro f
  simp only [wired,sites,List.flatMap_cons,flatten_fan]
  rfl

private theorem shared_names_poly :
    ComputableInPolyTime (fun p : Row × Row => sharedNames p.1 p.2) (encPair R R) V := by
  let names := map (fst N B)
  let ctx := fst (encPair R R) N
  let right := names.comp ctx.snd'
  let values := filterWithInput (test := fun (p : Row × Row) v => (p.2.map Prod.fst).contains v)
    (names.comp (fst R R)) (contains right (snd (encPair R R) N))
  exact (AutarkyProfile.dedup_poly N).comp values

private theorem row_compatible_poly :
    ComputableInPolyTime (fun p : Row × Row => rowCompatible p.1 p.2) (encPair R R) B :=
  bool_or' (beq (fst R R) (snd R R))
    (unary_le' ((length_list N).comp shared_names_poly) (const 1))

theorem linear_check_poly : ComputableInPolyTime linearCheck C B := by
  let ctx := fst (encPair C R) R
  have onRow := allWithInput (test := fun (p : Formula × Row) q => rowCompatible p.2 q)
    (fst C R) (row_compatible_poly.comp (ctx.snd'.prod (snd (encPair C R) R)))
  exact allWithInput (test := fun (f : Formula) r => f.all (rowCompatible r)) id' onRow

def hardImage (f : Formula) : Formula := wired (Quotient.Closure.terminalImage f)

private theorem hard_source_shape (f : Formula) : (Quotient.Closure.terminalImage f).IsExactThreeDistinct :=
  Hardness.source_shape _ _

theorem hard_image_poly : ComputableInPolyTime hardImage C C :=
  wired_poly.comp Quotient.Closure.terminal_image_poly

theorem hard_image_exact (f : Formula) :
    HasAutarky (hardImage f) ↔ f ∈ PositiveOneInExactThreeSAT :=
  (wired_autarky_iff (hard_source_shape f)).trans (Hardness.source_exact _ _)

theorem hard_image_linear (f : Formula) : LinearRows (hardImage f) :=
  wired_linear (linear_from_source (Quotient.Closure.terminal_image_linear f))

theorem hard_image_fixed (f : Formula) : Quotient.Closure.close (hardImage f) = hardImage f :=
  wired_quotient_fixed (hard_source_shape f)
    (linear_from_source (Quotient.Closure.terminal_image_linear f))

theorem live_support_lower {f : Formula} {h : List Nat} {a : Nat → Bool}
    (cert : Supported (wired f) h a) {v : Nat} (live : v ∈ (wired f).vars) (selected : v ∈ h) :
    2 * f.distinctVars.length + 2 ≤ h.dedup.length := by
  let ports := f.distinctVars.map primary ++ f.distinctVars.map duplicate
  have disjoint {x y : Nat} : primary x ≠ duplicate y := by
    unfold primary duplicate atCell
    omega
  have copy_injective : Function.Injective duplicate := by
    intro x y eq
    unfold duplicate atCell at eq
    omega
  have unique : ports.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(CNF.nodup_distinctVars f).map primary_injective,
      (CNF.nodup_distinctVars f).map copy_injective,?_⟩
    intro x fromPrimary y fromCopy
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp fromPrimary
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp fromCopy
    exact disjoint
  have lower {n : Nat} (used : n ∈ ports) : 16 ≤ n := by
    rcases List.mem_append.mp used with main | copy
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp main
      unfold primary atCell
      omega
    · obtain ⟨w,_,rfl⟩ := List.mem_map.mp copy
      unfold duplicate atCell
      omega
  have one := wired_anchor_active cert live selected
  have zero : 0 ∈ h := (block_forces (header_into f) cert (.inr ⟨1,one⟩)).1
  have allUnique : (0 :: 1 :: ports).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,unique⟩⟩
    · intro used
      rcases List.mem_cons.mp used with equal | later
      · omega
      · have := lower later
        omega
    · intro used
      have := lower used
      omega
  have allSelected : (0 :: 1 :: ports) ⊆ h.dedup := by
    intro x used
    apply List.mem_dedup.mpr
    rcases List.mem_cons.mp used with rfl | later
    · exact zero
    rcases List.mem_cons.mp later with rfl | inPorts
    · exact one
    rcases List.mem_append.mp inPorts with fromPrimary | fromCopy
    · obtain ⟨w,listed,rfl⟩ := List.mem_map.mp fromPrimary
      exact (wired_forces_primary cert one (CNF.mem_distinctVars.mp listed)).1
    · obtain ⟨w,listed,rfl⟩ := List.mem_map.mp fromCopy
      exact (wired_forces_primary cert one (CNF.mem_distinctVars.mp listed)).2
  have bound := allUnique.length_le_of_subset allSelected
  simp [ports] at bound
  omega

def LinearAutarky : Set Formula := {f | LinearRows f ∧ f ∈ ExactAutarky}

theorem linear_autarky_npComplete : NPComplete C LinearAutarky := by
  constructor
  · apply mem_NP_of_guard linear_check_poly exact_autarky_npComplete.1
    intro f
    change (LinearRows f ∧ f ∈ ExactAutarky) ↔ (linearCheck f = true ∧ f ∈ ExactAutarky)
    rw [linear_check_exact]
  · apply PositiveOneInExactThreeSAT_npComplete.2.trans
    refine ⟨hardImage,hard_image_poly,fun f => ?_⟩
    change f ∈ PositiveOneInExactThreeSAT ↔
      LinearRows (hardImage f) ∧ (hardImage f).IsExactThreeDistinct ∧ HasAutarky (hardImage f)
    exact ⟨fun yes => ⟨hard_image_linear f,wired_exact (hard_source_shape f),(hard_image_exact f).mpr yes⟩,
      fun yes => (hard_image_exact f).mp yes.2.2⟩

theorem P_eq_NP_if_linear_autarky_decider (fallback : Formula → Bool)
    (time : ComputableInPolyTime fallback C B)
    (correct : ∀ f, f.IsExactThreeDistinct → LinearRows f → (fallback f = true ↔ HasAutarky f))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have solve : PositiveOneInExactThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fallback ∘ hardImage,time.comp hard_image_poly,fun f => ?_⟩
    exact ((correct _ (wired_exact (hard_source_shape f)) (hard_image_linear f)).trans (hard_image_exact f)).symm
  exact PositiveOneInExactThreeSAT_npComplete.P_eq_NP_of_mem_P solve enc

private def control : Formula := [[(0,true),(1,true),(2,true)]]

theorem matched_attachment_control :
    (NeutralWires.wired control).length = 15 ∧
    (Quotient.prepare (NeutralWires.wired control)).length = 1 ∧
    (wired control).length = 50 ∧ Quotient.Closure.close (wired control) = wired control ∧
    HasAutarky (wired control) := by
  have old : (NeutralWires.wired control).length = 15 ∧
      Quotient.prepare (NeutralWires.wired control) = control.relabel NeutralWires.port :=
    Quotient.wired_body_replay
  have oldReduced : (Quotient.prepare (NeutralWires.wired control)).length = 1 := by
    exact (congrArg List.length old.2).trans rfl
  have shape : control.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide)
  have linear : LinearRows control := by
    intro r hr q hq
    exact fun _ _ _ _ _ _ _ => (List.mem_singleton.mp hr).trans (List.mem_singleton.mp hq).symm
  have sat : control.NAESatisfiable := ⟨fun x => x == 1,by decide⟩
  exact ⟨old.1,oldReduced,by decide +kernel,
    wired_quotient_fixed shape linear,(wired_autarky_iff shape).mpr sat⟩

#print axioms wired_poly
#print axioms linear_check_poly
#print axioms hard_image_poly
#print axioms hard_image_exact
#print axioms hard_image_linear
#print axioms hard_image_fixed
#print axioms live_support_lower
#print axioms linear_autarky_npComplete
#print axioms P_eq_NP_if_linear_autarky_decider
#print axioms matched_attachment_control

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.LinearWires
