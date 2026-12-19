import ResidualColourNeighbourhoodBoundaryNAENeutralWiresNative
import ResidualColourNeighbourhoodBoundaryNAERetainedNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 18500
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev W := encBits
private abbrev N := encNat
private abbrev B := encBool
private abbrev R := encClause N
private abbrev V := encList N
private abbrev Q := encPair C W
abbrev Certificate := Formula × List Bool

def certificateNames (p : Certificate) : List Nat := p.1.distinctVars.filter (SAT.assignment p.1 p.2)

def certificateValues (p : Certificate) : Nat → Bool := SAT.assignment p.1 (p.2.drop p.1.vars.length)

def certificateRows (p : Certificate) : Formula :=
  (TwoTerminal.localRows p.1 (certificateNames p)).map (RetainedBoundary.interior (certificateNames p))

def verifier (p : Certificate) : Bool :=
  !(certificateNames p).isEmpty && (certificateRows p).evalNAE (certificateValues p)

theorem verifier_exact (p : Certificate) : verifier p = true ↔
    (certificateNames p) ≠ [] ∧ Supported p.1 (certificateNames p) (certificateValues p) := by
  rw [verifier,Bool.and_eq_true,models_iff]
  refine and_congr (by simp) ?_
  constructor
  · exact fun all r used => all _ (List.mem_map_of_mem used)
  · intro valid q used
    obtain ⟨r,source,rfl⟩ := List.mem_map.mp used
    exact valid r source

private theorem certificate_names_poly : ComputableInPolyTime certificateNames Q V :=
  filterWithInput (test := fun (p : Certificate) v => SAT.assignment p.1 p.2 v)
    ((CNF.computableInPolyTime_distinctVars N).comp (fst C W)) SAT.computableInPolyTime_assignment

private theorem certificate_rows_poly : ComputableInPolyTime certificateRows Q C := by
  let data := (fst C W).prod certificate_names_poly
  let row := snd Q R
  let names := certificate_names_poly.comp (fst Q R)
  exact mapWithInput (f := fun p r => RetainedBoundary.interior (certificateNames p) r)
    (TwoTerminal.localRows_poly.comp data) (RetainedBoundary.interior_poly.comp (names.prod row))

theorem verifier_poly : ComputableInPolyTime verifier Q B := by
  let size := (length_list N).comp (vars_poly.comp (fst C W))
  let suffix := bitsDropWithInput (snd C W) size
  let ctx := fst Q N
  let bits := ((fst C W).prod suffix).comp ctx
  let values := SAT.computableInPolyTime_assignment.comp (bits.prod (snd Q N))
  let pos := CNF.computableInPolyTime_eval (σ := certificateValues) certificate_rows_poly values
  let neg := CNF.computableInPolyTime_eval (σ := fun p x => !(certificateValues p x)) certificate_rows_poly
    (bool_not.comp values)
  exact bool_and' (bool_not.comp ((listIsEmpty' N).comp certificate_names_poly)) (bool_and' pos neg)

def checkedReduce (p : Certificate) : Option Formula :=
  if verifier p then some (TwoTerminal.outsideRows p.1 (certificateNames p)) else none

theorem checked_reduce_projects {p : Certificate} {g : Formula} (out : checkedReduce p = some g)
    (a : Nat → Bool) : (g.evalNAE a = true) ↔ RetainedBoundary.Boundary p.1 (certificateNames p) a := by
  unfold checkedReduce at out
  split at out
  · rename_i valid
    obtain rfl := (Option.some.inj out).symm
    exact supported_projects ((verifier_exact p).mp valid).2 a
  · contradiction

theorem checked_reduce_poly : ComputableInPolyTime checkedReduce Q (encOption C) :=
  verifier_poly.ite ((optionSome C).comp
    (TwoTerminal.outsideRows_poly.comp ((fst C W).prod certificate_names_poly))) (const none)

private def AutarkyLanguage : Set Formula := {f | HasAutarky f}

theorem verifier_isVerifier : IsVerifier C (Polynomial.C 2 * Polynomial.X) verifier AutarkyLanguage := by
  refine IsVerifier.of_padding (fun f w _ good => ?_) (fun f found => ?_)
  · obtain ⟨nonempty,hit⟩ := (verifier_exact (f,w)).mp good
    obtain ⟨x,inside⟩ := List.exists_mem_of_ne_nil _ nonempty
    have live := CNF.mem_distinctVars.mp (List.mem_filter.mp inside).1
    exact ⟨certificateNames (f,w),certificateValues (f,w),⟨x,live,inside⟩,hit⟩
  · obtain ⟨h,a,⟨x,live,inH⟩,supported⟩ := found
    let maskBits := f.vars.map h.contains
    let valueBits := f.vars.map a
    have maskSize : maskBits.length = f.vars.length := List.length_map _
    have valueSize : valueBits.length = f.vars.length := List.length_map _
    refine ⟨maskBits ++ valueBits,?_,?_⟩
    · simp only [List.length_append,maskSize,valueSize,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
      have size : f.vars.length ≤ (C f).length := SAT.length_vars_le f
      omega
    · intro k
      let p : Certificate := (f,(maskBits ++ valueBits) ++ List.replicate k false)
      have maskRead {v : Nat} (appears : v ∈ f.vars) : v ∈ certificateNames p ↔ v ∈ h := by
        have read := SAT.assignment_vars_map_append f h.contains (valueBits ++ List.replicate k false) appears
        simp only [certificateNames,p,List.append_assoc,List.mem_filter,CNF.mem_distinctVars,appears,true_and]
        rw [read,List.contains_iff_mem]
      have suffix : p.2.drop f.vars.length = valueBits ++ List.replicate k false := by
        change ((maskBits ++ valueBits) ++ List.replicate k false).drop f.vars.length = _
        rw [← maskSize,List.append_assoc,List.drop_append_length]
      have values {v : Nat} (appears : v ∈ f.vars) : certificateValues p v = a v := by
        change SAT.assignment f (p.2.drop f.vars.length) v = a v
        rw [suffix]
        exact SAT.assignment_vars_map_append f a (List.replicate k false) appears
      apply (verifier_exact p).mpr
      refine ⟨List.ne_nil_of_mem (maskRead live |>.mpr inH),?_⟩
      intro r used
      obtain ⟨listed,l,has,selected⟩ := TwoTerminal.mem_local.mp used
      have lives (t : Lit) (inside : t ∈ r) : t.1 ∈ f.vars :=
        CNF.mem_vars.mpr ⟨r,listed,t.2,inside⟩
      have old := supported r (TwoTerminal.mem_local.mpr ⟨listed,l,has,(maskRead (lives l has)).mp selected⟩)
      obtain ⟨⟨u,hu,uh,yes⟩,⟨v,hv,vh,no⟩⟩ := (mixed_pair_iff ..).mp old
      apply (mixed_pair_iff ..).mpr
      exact ⟨⟨u,hu,(maskRead (lives u hu)).mpr uh,by simpa [Literal.eval,values (lives u hu)] using yes⟩,
        ⟨v,hv,(maskRead (lives v hv)).mpr vh,by simpa [Literal.eval,values (lives v hv)] using no⟩⟩

theorem exact_autarky_npComplete : NPComplete C ExactAutarky := by
  have member : AutarkyLanguage ∈ NP C := ⟨_,verifier,verifier_poly,verifier_isVerifier⟩
  refine ⟨mem_NP_of_guard EUThreeSAT.computableInPolyTime_syntaxCheck member ?_,exact_autarky_npHard⟩
  intro f
  change (f.IsExactThreeDistinct ∧ HasAutarky f) ↔ (EUThreeSAT.syntaxCheck f = true ∧ HasAutarky f)
  rw [EUThreeSAT.syntaxCheck_iff]

#print axioms verifier_poly
#print axioms checked_reduce_projects
#print axioms checked_reduce_poly
#print axioms verifier_isVerifier
#print axioms exact_autarky_npComplete

end CanonicalResidual.NAE.LowOccurrence.NeutralWires
