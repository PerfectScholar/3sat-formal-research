import ResidualColourNeighbourhoodBoundaryNAEJointFixedExact
import ResidualColourNeighbourhoodBoundaryNAEThreeOccurrenceNative

namespace CanonicalResidual.NAE.LowOccurrence.JointFixed

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open RetainedBoundary.EdgeQuotient

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF
private abbrev V := encList N

private theorem base_poly : ComputableInPolyTime (fun x : Nat => 9*x) N N :=
  binary_mul' (const 9) id'

private theorem patch_poly : ComputableInPolyTime patch N C := by
  let lit := snd N L
  let name := binary_add' (base_poly.comp (fst N L)) lit.fst'
  let emit := name.prod lit.snd'
  let rowCtx := fst (encPair N R) L
  let each := mapWithInput (f := fun (p : Nat × Row) (l : Lit) => (atSite p.1 l.1,l.2))
    (snd N R) (emit.comp (rowCtx.fst'.prod (snd (encPair N R) L)))
  exact mapWithInput (f := fun x r => r.relabel (atSite x)) (const (encOut := C) pattern) each

theorem padded_poly : ComputableInPolyTime padded C C := by
  have port : ComputableInPolyTime home N N := base_poly.of_enc_eq (fun x => by simp [home,atSite])
  let source := CNF.computableInPolyTime_relabel port
  let shell := flatMapWithInput (f := fun (_ : Formula) x => patch x)
    (CNF.computableInPolyTime_distinctVars N) (patch_poly.comp (snd C N))
  exact listAppend' source shell

theorem strip_poly : ComputableInPolyTime strip C C := by
  let atom := snd R L
  have tag : ComputableInPolyTime sourceRow R B :=
    allWithInput (test := fun (_ : Row) (l : Lit) => l.1 % 9 == 0) id'
      (beq (binary_mod' atom.fst' (const 9)) (const 0))
  exact (CNF.computableInPolyTime_relabel (binary_div' id' (const 9))).comp (filter tag)

theorem checked_strip_poly : ComputableInPolyTime checkedStrip C (encOption C) :=
  (beq (padded_poly.comp strip_poly) id').ite ((optionSome C).comp strip_poly) (const none)

def IsJointFixed (f : Formula) : Prop :=
  f.IsExactThreeDistinct ∧ GuardedPairs.close f = f ∧ LocalClosure.run f = (f,[])

theorem padded_joint_fixed {f : Formula} (width : f.IsExactThreeDistinct) : IsJointFixed (padded f) :=
  ⟨padded_exact_three width,padded_guard_fixed width,padded_local_fixed f⟩

def JointFixedLanguage : Set Formula := {f | IsJointFixed f ∧ f.NAESatisfiable}

private def reject : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)]]

private theorem reject_width : reject.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide)

private theorem reject_unsat : ¬ reject.NAESatisfiable := by
  rintro ⟨a,model⟩
  cases z : a 0 <;> cases o : a 1 <;> cases t : a 2 <;>
    simp [reject,CNF.evalNAE,CNF.eval_cons,Clause.eval_cons,Literal.eval,z,o,t] at model

def toJointFixed (f : Formula) : Formula :=
  if EUThreeSAT.syntaxCheck f then padded f else padded reject

theorem to_joint_fixed_poly : ComputableInPolyTime toJointFixed C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite padded_poly (const (padded reject))

theorem to_joint_fixed_promise (f : Formula) : IsJointFixed (toJointFixed f) := by
  unfold toJointFixed
  split
  · rename_i passes
    exact padded_joint_fixed ((EUThreeSAT.syntaxCheck_iff f).mp passes)
  · exact padded_joint_fixed reject_width

theorem to_joint_fixed_exact (f : Formula) : (toJointFixed f).NAESatisfiable ↔ f ∈ NAEEUThreeSAT := by
  change _ ↔ f.IsExactThreeDistinct ∧ f.NAESatisfiable
  cases checked : EUThreeSAT.syntaxCheck f
  · have notExact : ¬ f.IsExactThreeDistinct := by
      intro exactWidth
      have pass := (EUThreeSAT.syntaxCheck_iff f).mpr exactWidth
      simp [checked] at pass
    simp [toJointFixed,checked,padded_sat,reject_unsat,notExact]
  · have width := (EUThreeSAT.syntaxCheck_iff f).mp checked
    simp [toJointFixed,checked,padded_sat,width]

def fixedFlags (f : Formula) : Bool :=
  EUThreeSAT.syntaxCheck f && ((GuardedPairs.close f == f) && (LocalClosure.run f == (f,[])))

theorem fixed_flags_exact (f : Formula) : fixedFlags f = true ↔ IsJointFixed f := by
  simp [fixedFlags,IsJointFixed,EUThreeSAT.syntaxCheck_iff]

theorem fixed_flags_poly : ComputableInPolyTime fixedFlags C B :=
  bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck
    (bool_and' (beq GuardedPairs.close_poly id') (beq LocalClosure.run_poly (id'.prod (const (encOut := V) []))))

theorem joint_fixed_npComplete : NPComplete C JointFixedLanguage := by
  constructor
  · apply mem_NP_of_guard fixed_flags_poly NAESAT.mem_NP
    intro f
    change (IsJointFixed f ∧ f.NAESatisfiable) ↔ (fixedFlags f = true ∧ f.NAESatisfiable)
    rw [fixed_flags_exact]
  · apply NAEEUThreeSAT_npComplete.2.trans
    refine ⟨toJointFixed,to_joint_fixed_poly,fun f => ?_⟩
    change f ∈ NAEEUThreeSAT ↔ IsJointFixed (toJointFixed f) ∧ (toJointFixed f).NAESatisfiable
    rw [and_iff_right (to_joint_fixed_promise f),to_joint_fixed_exact]

theorem P_eq_NP_if_joint_fixed_decider (fallback : Formula → Bool)
    (time : ComputableInPolyTime fallback C B)
    (correct : ∀ f, IsJointFixed f → (fallback f = true ↔ f.NAESatisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have solver : NAEEUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fallback ∘ toJointFixed,time.comp to_joint_fixed_poly,fun f => ?_⟩
    exact ((correct _ (to_joint_fixed_promise f)).trans (to_joint_fixed_exact f)).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P solver enc

private def accept : Formula := [(0,false),(1,true),(2,true)] :: reject.drop 1

theorem same_support_opposite_decisions :
    let satCase := padded accept
    let unsatCase := padded reject
    IsJointFixed satCase ∧ IsJointFixed unsatCase ∧
    satCase.map (List.map Prod.fst) = unsatCase.map (List.map Prod.fst) ∧
    satCase.NAESatisfiable ∧ ¬ unsatCase.NAESatisfiable := by
  have width : accept.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide)
  have model : accept.NAESatisfiable := ⟨fun _ => false,by decide⟩
  exact ⟨padded_joint_fixed width,padded_joint_fixed reject_width,by decide,
    (padded_sat accept).mpr model,reject_unsat ∘ (padded_sat reject).mp⟩

#print axioms padded_joint_fixed
#print axioms checked_strip_poly
#print axioms to_joint_fixed_exact
#print axioms joint_fixed_npComplete
#print axioms P_eq_NP_if_joint_fixed_decider
#print axioms same_support_opposite_decisions

end CanonicalResidual.NAE.LowOccurrence.JointFixed
