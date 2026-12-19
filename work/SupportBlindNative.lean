import SupportBlindIndexed
import PvsNPNativeBridge
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-! Compile the distinct-support reduction on the binary-encoded 3-SAT input type. -/
namespace SupportBlindReduction

open Cslib Cslib.Complexity Cslib.Logic.PL DistinctSupports Turing.MultiTapeTM

private def nativeSource (v : Nat) : Nat := 8 + 2 * v
private def nativeCopy (i j : Nat) : Nat := 9 + 2 * (3 * i + j)

private def natLabel {m : Nat} : Labels m Nat → Nat
  | .inl v => nativeSource v
  | .inr (.inl (i, j)) => nativeCopy i.val j.val
  | .inr (.inr v) => v.val

private theorem natLabel_injective {m : Nat} : Function.Injective (natLabel (m := m)) := by
  intro a b eq
  rcases a with v | (⟨i, j⟩ | p) <;> rcases b with w | (⟨k, l⟩ | q)
  all_goals simp only [natLabel, nativeSource, nativeCopy] at eq
  · congr 1
    omega
  · omega
  · have := q.isLt
    omega
  · omega
  · have := j.isLt
    have := l.isLt
    have eqI : i = k := Fin.ext (by omega)
    have eqJ : j = l := Fin.ext (by omega)
    simp [eqI, eqJ]
  · have := q.isLt
    omega
  · have := p.isLt
    omega
  · have := p.isLt
    omega
  · exact congrArg (fun v => Sum.inr (Sum.inr v)) (Fin.ext eq)

private def nativeSign (c : Clause Nat) (j : Nat) : Bool := ((c[j]?).map Prod.snd).getD true

private def nativeMain (p : Clause Nat × Nat) : Clause Nat :=
  [(nativeCopy p.2 0, nativeSign p.1 0), (nativeCopy p.2 1, nativeSign p.1 1),
   (nativeCopy p.2 2, nativeSign p.1 2)]

private def nativeLink (i j : Nat) (value : Option (Literal Nat)) : CNF Nat :=
  value.elim [[(nativeCopy i j, false), (3, true), (4, true)]] fun l =>
    [[(nativeCopy i j, false), (nativeSource l.1, true), (3, true)],
     [(nativeCopy i j, true), (nativeSource l.1, false), (4, true)]]

private def nativeWires (p : Clause Nat × Nat) : CNF Nat :=
  (List.finRange 3).flatMap fun j => nativeLink p.2 j.val (p.1[j.val]?)

def native (f : CNF Nat) : CNF Nat :=
  (f.zipIdx.map nativeMain ++ f.zipIdx.flatMap nativeWires) ++ DistinctSupportPins.pins.relabel Fin.val

private theorem zipIdx_finRange (f : CNF Nat) :
    f.zipIdx = (List.finRange f.length).map (fun i => (f.get i, i.val)) := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp [List.getElem_zipIdx]

private theorem relabel_main (f : CNF Nat) (i : Fin f.length) :
    (buildMain f i).relabel natLabel = nativeMain (f.get i, i.val) := rfl

private theorem relabel_link {m : Nat} (i : Fin m) (j : Fin 3) (value : Option (Literal Nat)) :
    (linksAt i j value).relabel natLabel = nativeLink i.val j.val value := by
  cases value <;> rfl

private theorem relabel_native (f : CNF Nat) : native f = (encoded f).relabel natLabel := by
  unfold native encoded main wires CNF.relabel
  simp only [zipIdx_finRange, List.map_append, List.map_map, List.flatMap_map,
    Function.comp_def, relabel_main]
  congr 2
  · rw [List.map_flatMap]
    congr 1
    funext i
    rw [List.map_flatMap]
    unfold nativeWires
    congr 1
    funext j
    exact (relabel_link i j (slot f i j)).symm
  · funext c
    unfold Clause.relabel
    rw [List.map_map]
    rfl

theorem native_exact (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Nat → Bool, (native f).eval b = true ∧ b ∘ nativeSource = a := by
  rw [relabel_native]
  constructor
  · intro sat
    let b := Function.extend natLabel (lift f a) (fun _ => false)
    have agrees : b ∘ natLabel = lift f a := Function.extend_comp natLabel_injective _ _
    refine ⟨b, ?_, ?_⟩
    · rw [CNF.eval_relabel, agrees]
      exact lifted_model f width a sat
    · funext v
      exact congrFun agrees (source v)
  · rintro ⟨b, holds, same⟩
    rw [CNF.eval_relabel] at holds
    change project (m := f.length) (b ∘ natLabel) = a at same
    rw [← same]
    exact projected_model f width _ holds

theorem native_satisfiable (f : CNF Nat) (width : ∀ c ∈ f, c.length ≤ 3) :
    (native f).Satisfiable ↔ f.Satisfiable := by
  rw [relabel_native, CNF.satisfiable_relabel natLabel_injective, equisatisfiable f width]

theorem native_shape (f : CNF Nat) : DistinctThree (native f) := by
  rw [relabel_native]
  exact distinct_relabel natLabel natLabel_injective _ (encoded_distinct f)

theorem native_clause_bound (f : CNF Nat) : (native f).length ≤ 7 * f.length + 13 := by
  simpa [relabel_native, CNF.relabel] using encoded_clause_bound f

open ComputableInPolyTime

private abbrev encLit := encPair encNat encBool
private abbrev encCl := encList encLit
private abbrev encRow := encPair encCl encUnary

@[fun_prop]
private theorem nativeSource_poly : ComputableInPolyTime nativeSource encNat encNat := by
  unfold nativeSource
  fun_prop

@[fun_prop]
private theorem nativeCopy_poly (j : Nat) :
    ComputableInPolyTime (fun i => nativeCopy i j) encUnary encNat := by
  have h : ComputableInPolyTime (fun i => nativeCopy i j) encNat encNat := by
    unfold nativeCopy
    fun_prop
  exact h.comp unary_to_binary

@[fun_prop]
private theorem nativeSign_poly (j : Nat) :
    ComputableInPolyTime (fun c => nativeSign c j) encCl encBool := by
  have same (c : Clause Nat) : nativeSign c j = (c.getD j (0, true)).2 := by
    simp only [nativeSign, List.getD_eq_getElem?_getD]
    cases c[j]? <;> rfl
  rw [show (fun c => nativeSign c j) = _ from funext same]
  exact (snd encNat encBool).comp (listGetDWithInput id' (const j) (0, true))

private theorem nativeMain_poly : ComputableInPolyTime nativeMain encRow encCl := by
  unfold nativeMain
  fun_prop

private theorem nativeLink_poly (j : Nat) :
    ComputableInPolyTime (fun p : Clause Nat × Nat => nativeLink p.2 j (p.1[j]?))
      encRow encCNF := by
  have h : ComputableInPolyTime (fun p : Clause Nat × Nat => p.1[j]?) encRow (encOption encLit) :=
    ComputableInPolyTime.getElem? (fst encCl encUnary) (const j)
  unfold nativeLink
  refine optionElimWithInput (body := fun p l =>
    [[(nativeCopy p.2 j, false), (nativeSource l.1, true), (3, true)],
     [(nativeCopy p.2 j, true), (nativeSource l.1, false), (4, true)]]) h ?_ ?_
  · show ComputableInPolyTime (fun p : Clause Nat × Nat =>
        ([[(nativeCopy p.2 j, false), (3, true), (4, true)]] : CNF Nat)) encRow encCNF
    fun_prop
  · show ComputableInPolyTime (fun p : (Clause Nat × Nat) × Literal Nat =>
        ([[(nativeCopy p.1.2 j, false), (nativeSource p.2.1, true), (3, true)],
          [(nativeCopy p.1.2 j, true), (nativeSource p.2.1, false), (4, true)]] : CNF Nat))
        (encPair encRow encLit) encCNF
    fun_prop

private theorem nativeWires_poly : ComputableInPolyTime nativeWires encRow encCNF := by
  exact flatMapConst (List.finRange 3) (fun j _ => nativeLink_poly j.val)

theorem native_poly : ComputableInPolyTime native encCNF encCNF := by
  have hz : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx) encCNF (encList encRow) :=
    zipIdx encCl
  have hm := (ComputableInPolyTime.map nativeMain_poly).comp hz
  have hw := (flatten encCl).comp ((ComputableInPolyTime.map nativeWires_poly).comp hz)
  have hw' : ComputableInPolyTime (fun f : CNF Nat => f.zipIdx.flatMap nativeWires) encCNF encCNF := by
    change ComputableInPolyTime _ encCNF (encList encCl)
    simpa only [Function.comp_def, List.flatten_eq_flatMap, List.flatMap_map, id_eq] using hw
  exact listAppend' (listAppend' hm hw') (const _)

/-- The shape predicate only checks the clause representation. -/
def DistinctSupportSAT : Set (CNF Nat) := {f | DistinctThree f ∧ f.Satisfiable}

private def widthCheck (f : CNF Nat) : Bool := f.all fun c => decide (c.length ≤ 3)

/-- The width guard maps even out-of-language inputs to a fixed no-instance of the target shape. -/
def reduceThreeSAT (f : CNF Nat) : CNF Nat :=
  if widthCheck f then native f else native [[]]

theorem reduceThreeSAT_shape (f : CNF Nat) : DistinctThree (reduceThreeSAT f) := by
  unfold reduceThreeSAT
  split <;> exact native_shape _

theorem reduceThreeSAT_correct (f : CNF Nat) :
    f ∈ ThreeSAT ↔ reduceThreeSAT f ∈ DistinctSupportSAT := by
  have width_eq : widthCheck f = true ↔ ∀ c ∈ f, c.length ≤ 3 := by
    simp [widthCheck, List.all_eq_true]
  change ((∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable) ↔
    (DistinctThree (reduceThreeSAT f) ∧ (reduceThreeSAT f).Satisfiable)
  rw [← width_eq]
  by_cases width : widthCheck f = true
  · simpa [width, reduceThreeSAT, native_shape] using (native_satisfiable f (width_eq.mp width)).symm
  · have unsat : ¬ (native ([[]] : CNF Nat)).Satisfiable := by
      rw [native_satisfiable _ (by simp)]
      simp [CNF.Satisfiable, CNF.eval_cons]
    simp [width, reduceThreeSAT, unsat]

theorem reduceThreeSAT_poly : ComputableInPolyTime reduceThreeSAT encCNF encCNF := by
  have test : ComputableInPolyTime widthCheck encCNF encBool := by
    unfold widthCheck
    fun_prop
  unfold reduceThreeSAT
  exact test.ite native_poly (const _)

theorem polyTimeReducible_threeSAT_distinctSupportSAT :
    PolyTimeReducible encCNF encCNF ThreeSAT DistinctSupportSAT :=
  ⟨reduceThreeSAT, reduceThreeSAT_poly, reduceThreeSAT_correct⟩

theorem distinctSupportSAT_npHard : NPHard encCNF DistinctSupportSAT :=
  ThreeSAT_npHard.trans polyTimeReducible_threeSAT_distinctSupportSAT

private def supportSubset (c d : Clause Nat) : Bool :=
  c.all fun l => d.any fun r => decide (l.1 = r.1)

private theorem supportSubset_iff (c d : Clause Nat) :
    supportSubset c d = true ↔ support c ⊆ support d := by
  simp only [supportSubset, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h v hv
    obtain ⟨l, hl, rfl⟩ := support_mem.mp hv
    obtain ⟨r, hr, e⟩ := h l hl
    exact support_mem.mpr ⟨r, hr, e.symm⟩
  · intro h l hl
    obtain ⟨r, hr, e⟩ := support_mem.mp (h (support_mem.mpr ⟨l, hl, rfl⟩))
    exact ⟨r, hr, e.symm⟩

/-- Support equality checks only variable labels. Clause equality also checks signs and order. -/
def nativeShapeCheck (f : CNF Nat) : Bool :=
  f.all fun c =>
    decide (c.length = 3) && decide (CNF.numVars ([c] : CNF Nat) = 3) &&
      f.all fun d => (!(supportSubset c d && supportSubset d c) || decide (c = d))

theorem nativeShapeCheck_iff (f : CNF Nat) : nativeShapeCheck f = true ↔ DistinctThree f := by
  have card_eq (c : Clause Nat) : CNF.numVars ([c] : CNF Nat) = (support c).card := by
    simp [CNF.numVars, CNF.vars, support]
  simp only [nativeShapeCheck, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, card_eq]
  have pair_eq (c d : Clause Nat) :
      (!(supportSubset c d && supportSubset d c) || decide (c = d)) = true ↔
        (support c = support d → c = d) := by
    have eq : (supportSubset c d && supportSubset d c) = true ↔ support c = support d := by
      rw [Bool.and_eq_true, supportSubset_iff, supportSubset_iff]
      exact ⟨fun ⟨h, k⟩ => le_antisymm h k, fun h => by simp [h]⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, eq, decide_eq_true_eq]
    tauto
  simp only [pair_eq, DistinctThree]
  constructor
  · intro h
    exact ⟨fun c hc => (h c hc).1, fun c hc => (h c hc).2⟩
  · rintro ⟨first, second⟩ c hc
    exact ⟨first c hc, second c hc⟩

@[fun_prop]
private theorem supportSubset_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => supportSubset p.1 p.2)
      (encPair encCl encCl) encBool := by
  unfold supportSubset
  fun_prop

theorem nativeShapeCheck_poly : ComputableInPolyTime nativeShapeCheck encCNF encBool := by
  unfold nativeShapeCheck
  fun_prop

theorem distinctSupportSAT_mem_NP : DistinctSupportSAT ∈ NP encCNF := by
  have meaning : DistinctSupportSAT = {f | nativeShapeCheck f = true ∧ f ∈ ThreeSAT} := by
    ext f
    simp only [DistinctSupportSAT, Set.mem_ofPred_eq, nativeShapeCheck_iff, ThreeSAT]
    constructor
    · rintro ⟨shape, sat⟩
      exact ⟨shape, fun c hc => le_of_eq (shape.1 c hc).1, sat⟩
    · rintro ⟨shape, _, sat⟩
      exact ⟨shape, sat⟩
  rw [meaning]
  refine ⟨Polynomial.X, fun x => nativeShapeCheck x.1 && ThreeSAT.verifier x, ?_,
    ThreeSAT.isVerifier.guard⟩
  exact bool_and' (nativeShapeCheck_poly.comp (fst encCNF encBits))
    (ThreeSAT.computableInPolyTime_verifier)

theorem distinctSupportSAT_npComplete : NPComplete encCNF DistinctSupportSAT :=
  ⟨distinctSupportSAT_mem_NP, distinctSupportSAT_npHard⟩

abbrev DistinctSupportInput := {f : CNF Nat // DistinctThree f}

def encDistinctSupport : DistinctSupportInput ↪ List Bool :=
  (Function.Embedding.subtype DistinctThree).trans encCNF

/-- Both the runtime and correctness guarantees apply only to inputs of the restricted shape. -/
theorem P_eq_NP_of_distinct_support_solver (solver : DistinctSupportInput → Bool)
    (poly : ComputableInPolyTime solver encDistinctSupport encBool)
    (correct : ∀ f, solver f = true ↔ f.val.Satisfiable)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let reduce (f : CNF Nat) : DistinctSupportInput := ⟨reduceThreeSAT f, reduceThreeSAT_shape f⟩
  have time : ComputableInPolyTime reduce encCNF encDistinctSupport :=
    reduceThreeSAT_poly.of_enc_eq (fun _ => rfl)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ reduce) (poly.comp time) _ enc
  intro f
  rw [Function.comp_apply, correct, reduceThreeSAT_correct]
  change (reduceThreeSAT f).Satisfiable ↔ DistinctThree (reduceThreeSAT f) ∧ _
  simp [reduceThreeSAT_shape]

private theorem distinct_of_relabel {U V : Type} [DecidableEq U] [DecidableEq V]
    (g : U → V) (inj : Function.Injective g) (f : CNF U)
    (shape : DistinctThree (f.relabel g)) : DistinctThree f := by
  have rowMember (c : Clause U) (hc : c ∈ f) : c.relabel g ∈ f.relabel g :=
    List.mem_map.mpr ⟨c, hc, rfl⟩
  constructor
  · intro c hc
    obtain ⟨width, card⟩ := shape.1 _ (rowMember c hc)
    rw [support_relabel, Finset.card_image_of_injective _ inj] at card
    exact ⟨by simpa using width, card⟩
  · intro c hc d hd same
    have equal := shape.2 _ (rowMember c hc) _ (rowMember d hd) (by
      rw [support_relabel, support_relabel, same])
    apply (List.map_inj_right (f := fun l : Literal U => (g l.1, l.2)) ?_).mp equal
    intro a b h
    exact Prod.ext (inj (congrArg Prod.fst h)) (congrArg (fun l : V × Bool => l.2) h)

private theorem literalVarInFormula {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f)
    {l : Literal Nat} (hl : l ∈ c) : l.1 ∈ f.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c, hc, l.2, by simpa using hl⟩)

private def finiteSlot (f : CNF Nat) (c : {c : Clause Nat // c ∈ f})
    (l : {l : Literal Nat // l ∈ c.val}) : Literal (Fin f.distinctVars.length) :=
  (⟨f.distinctVars.idxOf l.val.1, List.idxOf_lt_length_of_mem (literalVarInFormula c.property l.property)⟩,
    l.val.2)

/-- Number just the variables occurring in the input, even if its natural-number labels are sparse. -/
def finiteView (f : CNF Nat) : CNF (Fin f.distinctVars.length) :=
  f.attach.map fun c => c.val.attach.map (finiteSlot f c)

private def restoreLabel (f : CNF Nat) (i : Fin f.distinctVars.length) : Nat := f.distinctVars.get i

private theorem restoreLabel_injective (f : CNF Nat) : Function.Injective (restoreLabel f) :=
  fun _ _ h => f.nodup_distinctVars.get_inj_iff.mp h

theorem finiteView_restore (f : CNF Nat) : (finiteView f).relabel (restoreLabel f) = f := by
  have clause_eq (c : {c : Clause Nat // c ∈ f}) :
      Clause.relabel (restoreLabel f) (c.val.attach.map (finiteSlot f c)) = c.val := by
    rw [Clause.relabel, List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val c.val]
    apply List.map_inj_left.mpr
    intro l _
    have read := List.getElem?_idxOf (literalVarInFormula c.property l.property)
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem
      (literalVarInFormula c.property l.property))] at read
    exact Prod.ext (Option.some.inj read) rfl
  rw [finiteView, CNF.relabel, List.map_map]
  simp only [Function.comp_def, clause_eq, List.attach_map_subtype_val]

theorem finiteView_shape (f : CNF Nat) (shape : DistinctThree f) :
    DistinctThree (finiteView f) := by
  apply distinct_of_relabel (restoreLabel f) (restoreLabel_injective f) (finiteView f)
  rw [finiteView_restore]
  exact shape

theorem finiteView_satisfiable (f : CNF Nat) :
    (finiteView f).Satisfiable ↔ f.Satisfiable := by
  rw [← CNF.satisfiable_relabel (restoreLabel_injective f) (finiteView f), finiteView_restore]

theorem reduceThreeSAT_finite_no_xor (f : CNF Nat) :
    AffineGateRows.extract (finiteView (reduceThreeSAT f)) = [] :=
  extraction_empty _ (finiteView_shape _ (reduceThreeSAT_shape f))

theorem reduceThreeSAT_finite_fixed (f : CNF Nat) :
    (MixedAffineProjection.transform (finiteView (reduceThreeSAT f))).constraints =
      ⟨[], finiteView (reduceThreeSAT f)⟩ :=
  projection_fixed_of_distinct _ (finiteView_shape _ (reduceThreeSAT_shape f))

section Replay

private def sparseFixture : CNF Nat :=
  [[(2 ^ 256, true), (2 ^ 512, false)], [], [(2 ^ 256, false)]]

-- Sparse labels are carried as binary names: the finite view has one slot per occurring name.
#guard (native sparseFixture).length == 28
#guard (native sparseFixture).vars.contains (8 + 2 * 2 ^ 512)
#guard (finiteView (native sparseFixture)).distinctVars.length == (native sparseFixture).distinctVars.length
#guard nativeShapeCheck (reduceThreeSAT [[(0, true), (1, true), (2, true), (3, true)]])
#guard !nativeShapeCheck [[(0, true), (1, true), (2, true)], [(2, false), (1, true), (0, true)]]

end Replay

end SupportBlindReduction

#print axioms SupportBlindReduction.native_exact
#print axioms SupportBlindReduction.native_satisfiable
#print axioms SupportBlindReduction.native_shape
#print axioms SupportBlindReduction.native_clause_bound
#print axioms SupportBlindReduction.native_poly
#print axioms SupportBlindReduction.reduceThreeSAT_shape
#print axioms SupportBlindReduction.reduceThreeSAT_correct
#print axioms SupportBlindReduction.reduceThreeSAT_poly
#print axioms SupportBlindReduction.distinctSupportSAT_npHard
#print axioms SupportBlindReduction.nativeShapeCheck_iff
#print axioms SupportBlindReduction.nativeShapeCheck_poly
#print axioms SupportBlindReduction.distinctSupportSAT_npComplete
#print axioms SupportBlindReduction.P_eq_NP_of_distinct_support_solver
#print axioms SupportBlindReduction.finiteView_restore
#print axioms SupportBlindReduction.finiteView_satisfiable
#print axioms SupportBlindReduction.reduceThreeSAT_finite_no_xor
#print axioms SupportBlindReduction.reduceThreeSAT_finite_fixed
