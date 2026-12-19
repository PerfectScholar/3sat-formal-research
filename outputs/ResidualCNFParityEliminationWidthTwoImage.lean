import ResidualCNFParityEliminationWidthTwo
import ResidualCNFParityEliminationSupportProjectionNative
import ResidualCNFParityEliminationCancellation
import Mathlib.Data.Nat.Pairing

/-! Realize short parity clauses in the image of the checked raw-CNF compiler. -/
namespace CanonicalResidual.ParityElimination.WidthTwo

open Cslib.Logic.PL
open PhaseJoin.Cofactor (Assignment)

def freeName (v : Nat) : Nat := 2 * v + 6

theorem freeName_injective : Function.Injective freeName := by
  intro u v equal
  unfold freeName at equal
  omega

def pairBinding (u v : Nat) : Binding :=
  let lo := min u v
  let hi := max u v
  (2 * Nat.pair lo hi + 7, freeName lo, freeName hi)

def extraBinding (l : ParityLiteral) : List Binding :=
  match l.1 with
  | [u,v] => [pairBinding u v]
  | _ => []

def imageDefinitions (f : ParityCNF) : List Binding :=
  cancelDefinitions 1 ++ f.flatten.flatMap extraBinding

def materialName : List Nat → Nat
  | [] => cancelOutput 0
  | [v] => freeName v
  | [u,v] => (pairBinding u v).1
  | _ => cancelOutput 0

def materialLiteral (l : ParityLiteral) : Literal Nat := (materialName l.1, l.2)

def materialBody (f : ParityCNF) : CNF Nat := f.map (List.map materialLiteral)

def materialize (f : ParityCNF) : CNF Nat := header (imageDefinitions f) ++ materialBody f

private theorem fixed_cases {d : Binding} (used : d ∈ cancelDefinitions 1) :
    d = (2,0,1) ∨ d = (3,0,1) ∨ d = (4,2,3) := by
  change d ∈ [(2,0,1),(3,0,1),(4,2,3)] at used
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using used

private theorem pair_key {u v x y : Nat} (key : (pairBinding u v).1 = (pairBinding x y).1) :
    pairBinding u v = pairBinding x y := by
  change 2 * Nat.pair (min u v) (max u v) + 7 = 2 * Nat.pair (min x y) (max x y) + 7 at key
  obtain ⟨lo,hi⟩ := Nat.pair_eq_pair.mp (show Nat.pair (min u v) (max u v) = Nat.pair (min x y) (max x y) by omega)
  simp [pairBinding,lo,hi]

private theorem extra_cases {l : ParityLiteral} {d : Binding} (used : d ∈ extraBinding l) :
    ∃ u v, l.1 = [u,v] ∧ d = pairBinding u v := by
  rcases l with ⟨names,bit⟩
  match names with
  | [u,v] => exact ⟨u,v,rfl,List.mem_singleton.mp used⟩
  | [] | [_] | _::_::_::_ => simp [extraBinding] at used

private theorem image_cases {f : ParityCNF} {d : Binding} (used : d ∈ imageDefinitions f) :
    d ∈ cancelDefinitions 1 ∨ ∃ u v, d = pairBinding u v := by
  rcases List.mem_append.mp used with fixed | pairs
  · exact Or.inl fixed
  · obtain ⟨l,_,inDef⟩ := List.mem_flatMap.mp pairs
    obtain ⟨u,v,_,key⟩ := extra_cases inDef
    exact Or.inr ⟨u,v,key⟩

private theorem fixed_small {d : Binding} (used : d ∈ cancelDefinitions 1) : d.1 ≤ 4 := by
  rcases fixed_cases used with rfl | rfl | rfl <;> decide

private theorem pair_large (u v : Nat) : 7 ≤ (pairBinding u v).1 := by
  change 7 ≤ 2 * Nat.pair (min u v) (max u v) + 7
  omega

private theorem unique_image (f : ParityCNF) : UniqueOutputs (imageDefinitions f) := by
  have compare (d e : Binding) (hd : d ∈ imageDefinitions f) (he : e ∈ imageDefinitions f)
      (same : d.1 = e.1) : d = e := by
    rcases image_cases hd with fixedD | ⟨u,v,rfl⟩
    · rcases image_cases he with fixedE | ⟨x,y,rfl⟩
      · rcases fixed_cases fixedD with rfl | rfl | rfl <;>
          rcases fixed_cases fixedE with rfl | rfl | rfl <;> first | rfl | contradiction
      · have hdSmall := fixed_small fixedD
        have heLarge := pair_large x y
        omega
    · rcases image_cases he with fixedE | ⟨x,y,rfl⟩
      · have hdLarge := pair_large u v
        have heSmall := fixed_small fixedE
        omega
      · exact pair_key same
  intro d used
  cases found : lookup (imageDefinitions f) d.1 with
  | none =>
    have impossible := List.find?_eq_none.mp found d used
    simp at impossible
  | some e =>
    have key := beq_iff_eq.mp (List.find?_some (p := fun x : Binding => x.1 == d.1) found)
    rw [compare e d (List.mem_of_find?_eq_some found) used key]

private theorem ordered_image {f : ParityCNF} (shape : Shape f) :
    ∀ d ∈ imageDefinitions f, d.2.1 < d.2.2 ∧ d.2.2 < d.1 := by
  intro d included
  rcases List.mem_append.mp included with fixed | pairs
  · rcases fixed_cases fixed with rfl | rfl | rfl <;> decide
  · obtain ⟨l,inFormula,inDef⟩ := List.mem_flatMap.mp pairs
    obtain ⟨row,inBody,inRow⟩ := List.mem_flatten.mp inFormula
    obtain ⟨u,v,names,rfl⟩ := extra_cases inDef
    have distinct := ((shape row inBody).2 l inRow).2
    rw [names] at distinct
    have sep : u ≠ v := by simpa using distinct
    have sort : min u v < max u v := by
      rcases lt_or_gt_of_ne sep with order | order
      · simpa [min_eq_left order.le, max_eq_right order.le] using order
      · simpa [min_eq_right order.le, max_eq_left order.le] using order
    have bound := Nat.right_le_pair (min u v) (max u v)
    change 2 * min u v + 6 < 2 * max u v + 6 ∧
      2 * max u v + 6 < 2 * Nat.pair (min u v) (max u v) + 7
    omega

private theorem ports_image {f : ParityCNF} (shape : Shape f) : PortsEarlier (imageDefinitions f) :=
  fun d used => ⟨(ordered_image shape d used).1.trans (ordered_image shape d used).2,
    (ordered_image shape d used).2⟩

private theorem free_unbound (f : ParityCNF) (v : Nat) : lookup (imageDefinitions f) (freeName v) = none := by
  apply List.find?_eq_none.mpr
  intro d used
  simp only [beq_iff_eq]
  rcases image_cases used with fixed | ⟨u,w,rfl⟩
  · have small := fixed_small fixed
    unfold freeName
    omega
  · unfold freeName pairBinding
    dsimp only
    omega

private theorem body_small {f : ParityCNF} (shape : Shape f) :
    ∀ row ∈ materialBody f, row.length ≤ 2 := by
  intro row used
  obtain ⟨r,inBody,rfl⟩ := List.mem_map.mp used
  simpa only [List.length_map] using (shape r inBody).1

private theorem header_width (defs : List Binding) : ∀ row ∈ header defs, row.length = 3 := by
  intro row included
  obtain ⟨d,_,hit⟩ := List.mem_flatMap.mp included
  simp only [PolarityProjection.xorRows,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl <;> rfl

theorem materialize_width {f : ParityCNF} (shape : Shape f) :
    ∀ row ∈ materialize f, row.length ≤ 3 := by
  intro row used
  rcases List.mem_append.mp used with h | h
  · exact le_of_eq (header_width _ _ h)
  · exact (body_small shape _ h).trans (by decide)

theorem materialize_discovered {f : ParityCNF} (shape : Shape f) :
    discover (materialize f) = imageDefinitions f := by
  have noSeeds : (materialBody f).flatMap seed = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro r used
    have small := body_small shape r used
    simp [seed,show r.length ≠ 3 by omega]
  unfold materialize discover
  rw [List.flatMap_append,seeds_header _ (ordered_image shape),noSeeds,List.append_nil]
  apply List.filter_eq_self.mpr
  intro d used
  apply (bindingPresent_iff ..).mpr
  intro r inOne
  obtain ⟨e,only,hit⟩ := List.mem_flatMap.mp inOne
  have same := List.mem_singleton.mp only
  subst e
  exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨d,used,hit⟩)

theorem materialize_strip {f : ParityCNF} (shape : Shape f) :
    strip (imageDefinitions f) (materialize f) = materialBody f := by
  unfold materialize strip
  rw [List.filter_append]
  have emptied : ((header (imageDefinitions f)).filter (fun r => !(header (imageDefinitions f)).contains r)) = [] :=
    List.filter_eq_nil_iff.mpr (fun r used => by simp [used])
  rw [emptied,List.nil_append]
  apply List.filter_eq_self.mpr
  intro r inBody
  have absent : r ∉ header (imageDefinitions f) := fun inHeader => by
    have three := header_width _ _ inHeader
    have two := body_small shape r inBody
    omega
  simp [absent]

private def readAssignment (b : Assignment) : Assignment := fun v => b (freeName v)

private theorem materialName_value {f : ParityCNF} (shape : Shape f) {b : Assignment}
    (model : (header (imageDefinitions f)).eval b = true) {row : List ParityLiteral} (inBody : row ∈ f)
    {l : ParityLiteral} (used : l ∈ row) :
    b (materialName l.1) = evalSupport (l.1.map freeName) b := by
  rcases l with ⟨names,bit⟩
  match names with
  | [] =>
    have both : (header (cancelDefinitions 1)).eval b = true ∧
        (header (f.flatten.flatMap extraBinding)).eval b = true := by
      simpa only [imageDefinitions,header,List.flatMap_append,CNF.eval_append,Bool.and_eq_true] using model
    have zero := cancel_output_false both.1 0 (by decide)
    exact zero
  | [u] => simp [materialName,evalSupport]
  | [u,v] =>
    have dIn : pairBinding u v ∈ imageDefinitions f := List.mem_append_right _
      (List.mem_flatMap.mpr ⟨([u,v],bit),List.mem_flatten.mpr ⟨row,inBody,used⟩,by simp [extraBinding]⟩)
    have value := (PolarityProjection.xorRows_exact ..).mp ((CNF.eval_flatMap_eq_true_iff ..).mp model _ dIn)
    change b (pairBinding u v).1 = (b (freeName (min u v)) ^^ b (freeName (max u v))) at value
    have same : (b (freeName (min u v)) ^^ b (freeName (max u v))) =
        (b (freeName u) ^^ b (freeName v)) := by
      rcases le_total u v with h | h
      · simp [min_eq_left h,max_eq_right h]
      · simp [min_eq_right h,max_eq_left h,Bool.xor_comm]
    simpa [materialName,evalSupport,Bool.add_eq_xor] using value.trans same
  | _::_::_::_ =>
    have tooLong := ((shape row inBody).2 _ used).1
    simp at tooLong

private theorem materialLiteral_eval {f : ParityCNF} (shape : Shape f) {b : Assignment}
    (model : (header (imageDefinitions f)).eval b = true) {row : List ParityLiteral} (inBody : row ∈ f)
    {l : ParityLiteral} (used : l ∈ row) :
    (materialLiteral l).eval b = (evalSupport l.1 (readAssignment b) == l.2) := by
  change (b (materialName l.1) == l.2) = _
  rw [materialName_value shape model inBody used]
  simp only [evalSupport,List.map_map]
  rfl

theorem materialBody_eval {f : ParityCNF} (shape : Shape f) {b : Assignment}
    (model : (header (imageDefinitions f)).eval b = true) :
    (materialBody f).eval b = parityEval f (readAssignment b) := by
  have rowEval (row : List ParityLiteral) (used : row ∈ f) :
      Clause.eval b (row.map materialLiteral) = row.any (fun l => evalSupport l.1 (readAssignment b) == l.2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval,List.any_map,Function.comp_def,List.any_eq_true]
    constructor
    · rintro ⟨l,inRow,sat⟩
      exact ⟨l,inRow,(materialLiteral_eval shape model used inRow).symm.trans sat⟩
    · rintro ⟨l,inRow,sat⟩
      exact ⟨l,inRow,(materialLiteral_eval shape model used inRow).trans sat⟩
  apply Bool.eq_iff_iff.mpr
  simp only [materialBody,CNF.eval,List.all_map,Function.comp_def,parityEval,List.all_eq_true]
  constructor
  · intro sat row used
    exact (rowEval row used).symm.trans (sat row used)
  · intro sat row used
    exact (rowEval row used).trans (sat row used)

private def liftAssignment (a : Assignment) : Assignment := fun v => a ((v - 6) / 2)

theorem materialize_exact {f : ParityCNF} (shape : Shape f) (a : Assignment) :
    parityEval f a = true ↔ ∃ b : Assignment, (materialize f).eval b = true ∧ ∀ v, b (freeName v) = a v := by
  constructor
  · intro sat
    let b := restoreAcyclic (imageDefinitions f) (liftAssignment a)
    have headSat : (header (imageDefinitions f)).eval b = true :=
      restoreAcyclic_header (ports_image shape) (unique_image f) (liftAssignment a)
    have agree : ∀ v, b (freeName v) = a v := by
      intro v
      rw [show b (freeName v) = liftAssignment a (freeName v) from restoreAcyclic_free _ (free_unbound f v)]
      simp [liftAssignment,freeName]
    have read : readAssignment b = a := funext agree
    refine ⟨b, ?_, agree⟩
    simp only [materialize,CNF.eval_append,Bool.and_eq_true]
    exact ⟨headSat,(materialBody_eval shape headSat).trans (read ▸ sat)⟩
  · rintro ⟨b,sat,agree⟩
    have read : readAssignment b = a := funext agree
    rw [materialize,CNF.eval_append,Bool.and_eq_true] at sat
    rw [← read,← materialBody_eval shape sat.1]
    exact sat.2

theorem materialize_compile {f : ParityCNF} (shape : Shape f) :
    compileVisible (materialize f) = some (compileBody (imageDefinitions f) (materialize f)) := by
  simp [compileVisible,materialize_discovered shape,
    (checkAcyclic_exact ..).mpr ⟨ports_image shape,unique_image f⟩]

theorem materialize_compiled_eval {f : ParityCNF} (shape : Shape f) (b : Assignment) :
    parityEval (compileBody (imageDefinitions f) (materialize f)) b = parityEval f (readAssignment b) := by
  rw [compileBody_eval (ports_image shape) (unique_image f),materialize_strip shape]
  have restored := restoreAcyclic_header (ports_image shape) (unique_image f) b
  rw [materialBody_eval shape restored]
  congr 1
  funext v
  exact restoreAcyclic_free b (free_unbound f v)

private theorem evalSupport_indicator (names : List Nat) (distinct : names.Nodup) (x : Nat) :
    evalSupport names (fun y => decide (y = x)) = decide (x ∈ names) := by
  rw [evalSupport,← List.sum_toFinset _ distinct]
  by_cases member : x ∈ names
  · rw [Finset.sum_eq_single x]
    · simp [member]
    · intro y _ different
      simp [different,Bool.zero_eq_false]
    · intro absent
      exact (absent (List.mem_toFinset.mpr member)).elim
  · have zero (y : Nat) (used : y ∈ names.toFinset) : (decide (y = x) : Bool) = 0 := by
      have different : y ≠ x := fun same => member (same ▸ List.mem_toFinset.mp used)
      simp [different,Bool.zero_eq_false]
    rw [Finset.sum_eq_zero zero]
    simp [member,Bool.zero_eq_false]

theorem materialize_support_perm {f : ParityCNF} (shape : Shape f)
    {row : List ParityLiteral} (inBody : row ∈ f) {l : ParityLiteral} (used : l ∈ row) :
    (supportAt (compileSupports (imageDefinitions f)) (materialName l.1)).Perm (l.1.map freeName) := by
  let defs := imageDefinitions f
  have earlier := ports_image shape
  have unique := unique_image f
  have same (a : Assignment) :
      evalSupport (supportAt (compileSupports defs) (materialName l.1)) a = evalSupport (l.1.map freeName) a := by
    rw [(compileSupports_correct defs earlier unique (materialName l.1)).1 a,
      materialName_value shape (restoreAcyclic_header earlier unique a) inBody used]
    unfold evalSupport
    apply congrArg List.sum
    apply List.map_congr_left
    intro y usedName
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp usedName
    exact restoreAcyclic_free a (free_unbound f z)
  have actual := compileSupports_distinct defs (materialName l.1)
  have expected := ((shape row inBody).2 l used).2.map freeName_injective
  apply (List.perm_ext_iff_of_nodup actual expected).mpr
  intro x
  have indicator := same (fun y => decide (y = x))
  rw [evalSupport_indicator _ actual,evalSupport_indicator _ expected] at indicator
  simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp indicator

theorem materialize_compiled_rows {f : ParityCNF} (shape : Shape f) :
    compileBody (imageDefinitions f) (materialize f) =
      f.map (List.map fun l => (supportAt (compileSupports (imageDefinitions f)) (materialName l.1),l.2)) := by
  simp [compileBody,materialize_strip shape,translateBody,materialBody,materialLiteral,List.map_map,Function.comp_def]

theorem materialize_compiled_shape {f : ParityCNF} (shape : Shape f) :
    Shape (compileBody (imageDefinitions f) (materialize f)) := by
  intro row used
  rw [materialize_compiled_rows shape] at used
  obtain ⟨orig,inBody,rfl⟩ := List.mem_map.mp used
  refine ⟨by simpa only [List.length_map] using (shape orig inBody).1,?_⟩
  intro l usedTest
  obtain ⟨v,inRow,rfl⟩ := List.mem_map.mp usedTest
  have distinct := compileSupports_distinct (imageDefinitions f) (materialName v.1)
  have equal := (materialize_support_perm shape inBody inRow).length_eq
  have count := ((shape orig inBody).2 v inRow).1
  refine ⟨?_,distinct⟩
  change (supportAt (compileSupports (imageDefinitions f)) (materialName v.1)).length ≤ 2
  rw [equal,List.length_map]
  exact count

theorem materialize_compiled_sat {f : ParityCNF} (shape : Shape f) :
    (∃ b : Assignment, parityEval (compileBody (imageDefinitions f) (materialize f)) b = true) ↔
      ∃ a : Assignment, parityEval f a = true := by
  constructor
  · rintro ⟨b,sat⟩
    exact ⟨readAssignment b,(materialize_compiled_eval shape b).symm.trans sat⟩
  · rintro ⟨a,sat⟩
    refine ⟨liftAssignment a,?_⟩
    rw [materialize_compiled_eval shape]
    have read : readAssignment (liftAssignment a) = a := by
      funext v
      simp [readAssignment,liftAssignment,freeName]
    exact read.symm ▸ sat

end CanonicalResidual.ParityElimination.WidthTwo

#print axioms CanonicalResidual.ParityElimination.WidthTwo.materialize_exact
#print axioms CanonicalResidual.ParityElimination.WidthTwo.materialize_compile
#print axioms CanonicalResidual.ParityElimination.WidthTwo.materialize_compiled_eval
#print axioms CanonicalResidual.ParityElimination.WidthTwo.materialize_support_perm
#print axioms CanonicalResidual.ParityElimination.WidthTwo.materialize_compiled_shape
#print axioms CanonicalResidual.ParityElimination.WidthTwo.materialize_compiled_sat
