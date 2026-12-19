import ResidualColourNeighbourhoodBoundaryNAERetainedPaths
import ResidualColourNeighbourhoodBoundaryNAERetainedNative

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.PathFibre

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 17500
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N
private abbrev J := encPair R U

abbrev encMasked := encPair encCNF (encList encNat)

private theorem lift_poly : ComputableInPolyTime lift L L :=
  (binary_mul' (const 2) (fst N B)).prod (snd N B)

private theorem name_poly (j : Nat) :
    ComputableInPolyTime (fun p : Row × Nat => insideName p.2 j) J N :=
  (binary_add' (binary_mul' (const 4) (unary_to_binary.comp (snd R U))) (const (2*j+1))).of_enc_eq
    (fun p => congrArg N (Nat.add_assoc (4*p.2) (2*j) 1))

private theorem gate_poly :
    ComputableInPolyTime (fun p : Row × Nat => gate p.1 p.2) J C := by
  let lit (j : Nat) := lift_poly.comp ((EUThreeSAT.computableInPolyTime_literalAt j).comp (fst R U))
  let pos := const (encIn := J) (encOut := B) true
  let neg := const (encIn := J) (encOut := B) false
  let endRow := const (encIn := J) (encOut := R) []
  let p := name_poly 0
  let q := name_poly 1
  let x := cons' (lit 0) (cons' (p.prod pos) (cons' (q.prod pos) endRow))
  let yBoth := cons' (lit 1) (cons' (p.prod neg) (cons' (q.prod neg) endRow))
  let yOne := cons' (lit 1) (cons' (p.prod pos) (cons' (q.prod neg) endRow))
  let z := cons' (lit 2) (cons' (p.prod neg) (cons' (q.prod pos) endRow))
  exact cons' x (cons' yBoth (cons' yOne (cons' z (const []))))

private theorem private_names_poly :
    ComputableInPolyTime (fun p : Row × Nat => privateNames p.2) J V :=
  cons' (name_poly 0) (cons' (name_poly 1) (const []))

theorem image_poly : ComputableInPolyTime image C C :=
  (flatten R).comp ((map gate_poly).comp (zipIdx R))

theorem hidden_poly : ComputableInPolyTime hidden C V :=
  (flatten N).comp ((map private_names_poly).comp (zipIdx R))

def HasAnswer : Set (Formula × List Nat) :=
  {p | fits p.1 p.2 = true ∧ ∃ pins : List Nat, query p.1 p.2 pins = some true}

theorem has_answer_iff (f : Formula) (h : List Nat) :
    (f,h) ∈ HasAnswer ↔ fits f h = true ∧ f.NAESatisfiable := by
  constructor
  · rintro ⟨fitsH,pins,pass⟩
    obtain ⟨a,good,_⟩ := (query_exact pass).mp rfl
    exact ⟨fitsH,a,good⟩
  · rintro ⟨fitsH,model⟩
    obtain ⟨pins,_,yes⟩ := (sat_via_queries fitsH).mp model
    exact ⟨fitsH,pins,yes⟩

private def rejectingSource : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)]]

private theorem rejecting_shape : rejectingSource.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide)

private theorem rejecting_unsat : ¬ rejectingSource.NAESatisfiable := by
  rintro ⟨a,live⟩
  cases av : a 0 <;> cases bv : a 1 <;> cases cv : a 2 <;>
    simp [rejectingSource,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,
      Clause.eval_cons,Clause.eval_nil,Literal.eval,av,bv,cv] at live

def sanitized (f : Formula) : Formula :=
  if EUThreeSAT.syntaxCheck f then f else rejectingSource

theorem sanitized_shape (f : Formula) : (sanitized f).IsExactThreeDistinct := by
  unfold sanitized
  split
  next yes => exact (EUThreeSAT.syntaxCheck_iff f).mp yes
  next _ => exact rejecting_shape

def reductionInput (f : Formula) : Formula × List Nat :=
  (image (sanitized f),hidden (sanitized f))

theorem reduction_input_poly : ComputableInPolyTime reductionInput C encMasked :=
  (image_poly.prod hidden_poly).comp
    (EUThreeSAT.computableInPolyTime_syntaxCheck.ite (id' (encIn := C)) (const rejectingSource))

theorem all_reductions_have_edge_mask (f : Formula) :
    (reductionInput f).1.IsExactThreeDistinct ∧ fits (reductionInput f).1 (reductionInput f).2 = true :=
  ⟨image_exact_three _,fits_image _⟩

theorem image_mask_maximal {f : Formula} {x : Nat}
    (visible : x ∈ outsideNames (image f) (hidden f)) : fits (image f) (hidden f ++ [x]) ≠ true := by
  intro larger
  obtain ⟨present,oldOff⟩ := mem_outside_names.mp visible
  obtain ⟨r,used,bit,on⟩ := CNF.mem_vars.mp present
  have old : (x,bit) ∈ exterior (hidden f) r :=
    List.mem_filter.mpr ⟨on,by simp [oldOff]⟩
  have single : exterior (hidden f) r = [(x,bit)] := by
    generalize hs : exterior (hidden f) r = ext at old
    have size : ext.length = 1 := hs ▸ image_outside_one used
    rcases ext with _ | ⟨head,_ | ⟨next,rest⟩⟩
    · contradiction
    · exact congrArg (fun l => [l]) (List.mem_singleton.mp old).symm
    · simp at size
  obtain ⟨other,found,outside⟩ := (exact_three_mask_iff_hit (image_exact_three f) _).mp larger r used
  have still : other ∈ exterior (hidden f) r :=
    List.mem_filter.mpr ⟨found,by
      have off := (mem_outside_names.mp outside).2
      have offOld : other.1 ∉ hidden f := fun bad => off (List.mem_append_left _ bad)
      simp [offOld]⟩
  rw [single] at still
  obtain rfl := List.mem_singleton.mp still
  exact (mem_outside_names.mp outside).2 (by simp)

theorem reduction_exact (f : Formula) : f ∈ NAEEUThreeSAT ↔ reductionInput f ∈ HasAnswer := by
  change (f.IsExactThreeDistinct ∧ f.NAESatisfiable) ↔
    (image (sanitized f),hidden (sanitized f)) ∈ HasAnswer
  rw [has_answer_iff,fits_image,image_sat (sanitized_shape f)]
  by_cases checked : EUThreeSAT.syntaxCheck f = true
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp checked
    simp [sanitized,checked,shape]
  · have bad : ¬ f.IsExactThreeDistinct := fun shape => checked ((EUThreeSAT.syntaxCheck_iff f).mpr shape)
    simp [sanitized,checked,bad,rejecting_unsat]

theorem reduction : PolyTimeReducible C encMasked NAEEUThreeSAT HasAnswer :=
  ⟨reductionInput,reduction_input_poly,reduction_exact⟩

private def toNAE (p : Formula × List Nat) : Formula :=
  if fits p.1 p.2 then p.1 else [[]]

private theorem toNAE_reduction : PolyTimeReducible encMasked C HasAnswer NAESAT := by
  refine ⟨toNAE,fits_poly.ite (fst C V) (const [[]]),?_⟩
  rintro ⟨f,h⟩
  rw [has_answer_iff]
  change (_ ∧ _) ↔ (toNAE (f,h)).NAESatisfiable
  by_cases safe : fits f h = true
  · simp [toNAE,safe]
  · have impossible : ¬ (CNF.NAESatisfiable ([[]] : Formula)) := by
      rintro ⟨a,good⟩
      have bad := (models_iff _ _).mp good [] List.mem_cons_self
      exact Bool.false_ne_true bad.1
    simp [toNAE,safe,impossible]

theorem exterior_selection_np_complete : NPComplete encMasked HasAnswer :=
  ⟨toNAE_reduction.mem_NP NAESAT.mem_NP,NAEEUThreeSAT_npHard.trans reduction⟩

theorem P_eq_NP_if_selects_pins (decider : Formula × List Nat → Bool)
    (time : ComputableInPolyTime decider encMasked B)
    (correct : ∀ f, decider (reductionInput f) = true ↔ reductionInput f ∈ HasAnswer)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have yes : NAEEUThreeSAT ∈ P C :=
    mem_P.mpr ⟨decider ∘ reductionInput,time.comp reduction_input_poly,
      fun f => (reduction_exact f).trans (correct f).symm⟩
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P yes enc

#print axioms reduction_input_poly
#print axioms all_reductions_have_edge_mask
#print axioms image_mask_maximal
#print axioms exterior_selection_np_complete
#print axioms P_eq_NP_if_selects_pins

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.PathFibre

