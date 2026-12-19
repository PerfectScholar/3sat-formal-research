import ResidualCNFParityEliminationSupportProjectionNative
import ResidualCNFParityEliminationCancellation
import ResidualCNFParityEliminationConstants

/-! The semantic compiler detects all cancelling outputs on the unbounded fixture. -/
namespace CanonicalResidual.ParityElimination

open Cslib.Logic.PL

private theorem fixture_ordered (n : Nat) :
    ∀ d ∈ cancelDefinitions n, d.2.1 < d.2.2 ∧ d.2.2 < d.1 := by
  intro g used
  obtain ⟨i,_,group⟩ := List.mem_flatMap.mp used
  simp only [cancelGroup,List.mem_cons,List.not_mem_nil,or_false] at group
  rcases group with rfl | rfl | rfl <;> simp [copyLeft,copyRight,cancelOutput]

private theorem fixture_ports (n : Nat) : PortsEarlier (cancelDefinitions n) :=
  fun d used => ⟨(fixture_ordered n d used).1.trans (fixture_ordered n d used).2,
    (fixture_ordered n d used).2⟩

private theorem fixture_key_eq {n : Nat} {d e : Binding}
    (hd : d ∈ cancelDefinitions n) (he : e ∈ cancelDefinitions n) (key : d.1 = e.1) : d = e := by
  obtain ⟨i,_,h₁⟩ := List.mem_flatMap.mp hd
  obtain ⟨j,_,h₂⟩ := List.mem_flatMap.mp he
  simp only [cancelGroup,List.mem_cons,List.not_mem_nil,or_false] at h₁ h₂
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
    simp only [copyLeft,copyRight,cancelOutput] at key ⊢
  all_goals
    have same : i = j := by omega
    subst j
    first | rfl | omega

private theorem fixture_unique (n : Nat) : UniqueOutputs (cancelDefinitions n) := by
  intro d used
  cases found : lookup (cancelDefinitions n) d.1 with
  | none =>
    have conflict := List.find?_eq_none.mp found d used
    simp at conflict
  | some e =>
    have key := beq_iff_eq.mp (List.find?_some (p := fun g : Binding => g.1 == d.1) found)
    rw [fixture_key_eq (List.mem_of_find?_eq_some found) used key]

theorem cancel_support_empty (n i : Nat) (small : i < n) :
    supportAt (compileSupports (cancelDefinitions n)) (cancelOutput i) = [] := by
  let defs := cancelDefinitions n
  let table := compileSupports defs
  have stable (a : Nat → Bool) : restoreAcyclic defs a (cancelOutput i) = false :=
    cancel_output_false (restoreAcyclic_header (fixture_ports n) (fixture_unique n) a) i small
  change supportAt table (cancelOutput i) = []
  cases form : supportAt table (cancelOutput i) with
  | nil => rfl
  | cons x rest =>
    have seen : x ∈ supportAt table (cancelOutput i) := by simp [form]
    obtain ⟨a,b,_,changes⟩ := (support_essential defs (fixture_ports n) (fixture_unique n)
      (cancelOutput i) x).mp seen
    exact (changes ((stable a).trans (stable b).symm)).elim

private theorem fixture_strip (n : Nat) (bit : Bool) :
    strip (cancelDefinitions n) (cancelFixture n bit) = cancelUnits n bit := by
  unfold strip cancelFixture
  rw [List.filter_append]
  have remove : (header (cancelDefinitions n)).filter
      (fun r => !(header (cancelDefinitions n)).contains r) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r used
    simp [used]
  rw [remove,List.nil_append]
  apply List.filter_eq_self.mpr
  intro r used
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
  have no : [(cancelOutput i,bit)] ∉ header (cancelDefinitions n) := by
    intro rows
    obtain ⟨d,_,inside⟩ := List.mem_flatMap.mp rows
    simp [PolarityProjection.xorRows] at inside
  simp [no]

theorem compileVisible_cancelFixture (n : Nat) (bit : Bool) :
    compileVisible (cancelFixture n bit) = some (List.replicate n [([],bit)]) := by
  have ok : checkAcyclic (cancelDefinitions n) = true :=
    (checkAcyclic_exact ..).mpr ⟨fixture_ports n,fixture_unique n⟩
  unfold compileVisible
  dsimp only
  rw [cancel_discovered,ok]
  simp only [ite_true,compileBody,translateBody,fixture_strip,cancelUnits,List.map_map,Function.comp_def,
    List.map_cons,List.map_nil]
  have each (i : Nat) (used : i ∈ List.range n) :
      [(supportAt (compileSupports (cancelDefinitions n)) (cancelOutput i),bit)] =
        ([([],bit)] : List ParityLiteral) := by
    rw [cancel_support_empty n i (List.mem_range.mp used)]
  rw [List.map_congr_left each]
  simp

def constantResidual (n : Nat) (bit : Bool) : CNF Nat :=
  if bit then List.replicate n [] else []

private theorem fixture_fold (n : Nat) (bit : Bool) :
    simplifyConstants (cancelFixture n bit) = header (cancelDefinitions n) ++ constantResidual n bit := by
  let defs := cancelDefinitions n
  let table := compileSupports defs
  let rewriteRow := fun r : Clause Nat => if (header defs).contains r then [r] else foldConstantRow table r
  have yes : checkAcyclic defs = true := (checkAcyclic_exact ..).mpr ⟨fixture_ports n,fixture_unique n⟩
  have headerKept : (header defs).flatMap rewriteRow = header defs := by
    have same : (header defs).flatMap rewriteRow = (header defs).flatMap (fun r => [r]) := by
      apply List.flatMap_congr
      intro r used
      simp [rewriteRow,used]
    rw [same]
    simp
  have units : (cancelUnits n bit).flatMap rewriteRow = constantResidual n bit := by
    rw [cancelUnits,List.flatMap_map]
    have each (i : Nat) (used : i ∈ List.range n) :
        rewriteRow [(cancelOutput i,bit)] = (if bit then [[]] else []) := by
      have absent : [(cancelOutput i,bit)] ∉ header defs := by
        intro seen
        obtain ⟨g,_,row⟩ := List.mem_flatMap.mp seen
        simp [PolarityProjection.xorRows] at row
      have zero : zeroSupport table (cancelOutput i) = true := by
        simp [zeroSupport,table,defs,cancel_support_empty n i (List.mem_range.mp used)]
      cases bit <;> simp [rewriteRow,absent,foldConstantRow,knownTrue,zero]
    have fixed : ((List.range n).flatMap (fun i => rewriteRow [(cancelOutput i,bit)])) =
        (List.range n).flatMap (fun _ => if bit then [[]] else []) :=
      List.flatMap_congr (fun i used => each i used)
    rw [fixed]
    have repeatEmpty (indices : List Nat) :
        indices.flatMap (fun _ => [([] : Clause Nat)]) = List.replicate indices.length [] := by
      induction indices with
      | nil => rfl
      | cons i rest ih => simp [ih,List.replicate_succ]
    cases bit <;> simp [constantResidual,repeatEmpty]
  unfold simplifyConstants
  dsimp only
  rw [cancel_discovered]
  change (if checkAcyclic defs then (header defs ++ cancelUnits n bit).flatMap rewriteRow else _) = _
  simp only [yes,↓reduceIte,List.flatMap_append,headerKept,units]
  rfl

private theorem dropUnused_empty_context (defs : List Binding) (rest : CNF Nat)
    (unique : UniqueOutputs defs) (ordered : ∀ d ∈ defs, d.2.1 < d.2.2 ∧ d.2.2 < d.1)
    (emptyRows : ∀ row ∈ rest, row = []) : dropUnused (header defs ++ rest) = rest := by
  let f := header defs ++ rest
  have ports : PortsEarlier defs := fun d hd => ⟨(ordered d hd).1.trans (ordered d hd).2,(ordered d hd).2⟩
  have none : [] ∉ header defs := by
    intro found
    obtain ⟨d,_,shape⟩ := List.mem_flatMap.mp found
    simp [PolarityProjection.xorRows] at shape
  have starts : rest.flatMap seed = [] := List.flatMap_eq_nil_iff.mpr fun r hr => by
    rw [emptyRows r hr]
    simp [seed]
  have discovers : discover f = defs := by
    unfold f discover
    rw [List.flatMap_append,seeds_header defs ordered,starts,List.append_nil]
    apply List.filter_eq_self.mpr
    intro d used
    apply (bindingPresent_iff ..).mpr
    intro r found
    obtain ⟨e,one,shape⟩ := List.mem_flatMap.mp found
    have same := List.mem_singleton.mp one
    subst e
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨d,used,shape⟩)
  have stripped : strip defs f = rest := by
    unfold f strip
    rw [List.filter_append,List.filter_eq_nil_iff.mpr (fun r used => by simp [used]),List.nil_append]
    exact List.filter_eq_self.mpr (fun r used => by simp [emptyRows r used,none])
  have noNames : rest.vars = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v hit
    obtain ⟨r,used,b,lit⟩ := CNF.mem_vars.mp hit
    rw [emptyRows r used] at lit
    exact List.not_mem_nil lit
  have noMarks : neededNames defs (strip defs f).vars = [] := by
    rw [stripped,noNames]
    unfold neededNames
    induction reverseOrder defs with
    | nil => rfl
    | cons d rest ih => simp [List.foldl_cons,markInputs,ih]
  have allHidden : hiddenDefinitions defs f = defs := by
    unfold hiddenDefinitions
    rw [noMarks]
    simp
  change dropUnused f = rest
  rw [dropUnused,discovers,drop_hidden_eq_strip ports unique,allHidden,stripped]

theorem simplifyAndDrop_cancelFixture (n : Nat) (bit : Bool) :
    simplifyAndDrop (cancelFixture n bit) = constantResidual n bit := by
  rw [simplifyAndDrop,fixture_fold]
  apply dropUnused_empty_context _ _ (fixture_unique n) (fixture_ordered n)
  intro r used
  cases bit <;> simp [constantResidual] at used
  exact used.2

end CanonicalResidual.ParityElimination

#print axioms CanonicalResidual.ParityElimination.cancel_support_empty
#print axioms CanonicalResidual.ParityElimination.compileVisible_cancelFixture
#print axioms CanonicalResidual.ParityElimination.simplifyAndDrop_cancelFixture
