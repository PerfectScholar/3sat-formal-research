import ResidualColourNeighbourhoodBoundaryNAEPrefixPairChoicesFixed
import ResidualColourNeighbourhoodBoundaryNAEPrefixAutarkyNative
import ResidualColourNeighbourhoodBoundaryNAEJointFixedNative

namespace CanonicalResidual.NAE.LowOccurrence.PrefixAutarky.PairChoices

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open JointFixed (atSite home)

set_option maxRecDepth 18500
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev C := encCNF

theorem orient_row_poly (choice : Choice) : ComputableInPolyTime (orientRow choice) R R := by
  let tail := listTail L
  let tail₂ := tail.comp tail
  let tail₃ := tail.comp tail₂
  let head := listHeadDWithInput (id' (encIn := R)) (const (0,false))
  let next := head.comp tail
  let last := head.comp tail₂
  let short := (listIsEmpty' L).comp tail₂
  cases choice with
  | firstSecond => exact id'
  | firstThird =>
    exact (short.ite id' (cons' head (cons' last (cons' next tail₃)))).of_enc_eq
      (fun r => by rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,t⟩⟩⟩ <;> rfl)
  | secondThird =>
    exact (short.ite id' (cons' last (cons' next (cons' head tail₃)))).of_enc_eq
      (fun r => by rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,t⟩⟩⟩ <;> rfl)

theorem orient_poly (choice : Choice) : ComputableInPolyTime (orient choice) C C := map (orient_row_poly choice)

theorem reduce_with_poly (choice : Choice) : ComputableInPolyTime (reduceWith choice) C C :=
  (orient_poly choice).comp (reduce_poly.comp (orient_poly choice))

private theorem address_poly : ComputableInPolyTime (fun x : Nat => 9*x) N N := binary_mul' (const 9) id'

private theorem patch_poly : ComputableInPolyTime patch N C := by
  let slot := snd N L
  let name := binary_add' (address_poly.comp (fst N L)) slot.fst'
  let emit := name.prod slot.snd'
  let ctx := fst (encPair N R) L
  let row := mapWithInput (f := fun (p : Nat × Row) (l : Lit) => (atSite p.1 l.1,l.2))
    (snd N R) (emit.comp (ctx.fst'.prod (snd (encPair N R) L)))
  exact mapWithInput (f := fun x r => r.relabel (atSite x)) (const (encOut := C) template) row

theorem padded_poly : ComputableInPolyTime padded C C := by
  have port : ComputableInPolyTime home N N := address_poly.of_enc_eq (fun x => by simp [home,atSite])
  exact listAppend' (CNF.computableInPolyTime_relabel port)
    (flatMapWithInput (f := fun (_ : Formula) x => patch x)
      (CNF.computableInPolyTime_distinctVars N) (patch_poly.comp (snd C N)))

def AllFixed (f : Formula) : Prop := f.IsExactThreeDistinct ∧ ∀ choice, reduceWith choice f = f

theorem padded_all_fixed {f : Formula} (width : f.IsExactThreeDistinct) : AllFixed (padded f) :=
  ⟨padded_exact width,padded_fixed f⟩

def toAllFixed (f : Formula) : Formula := padded (JointFixed.toJointFixed f)

theorem to_all_fixed_poly : ComputableInPolyTime toAllFixed C C := padded_poly.comp JointFixed.to_joint_fixed_poly

theorem to_all_fixed_promise (f : Formula) : AllFixed (toAllFixed f) :=
  padded_all_fixed (JointFixed.to_joint_fixed_promise f).1

theorem to_all_fixed_exact (f : Formula) : (toAllFixed f).NAESatisfiable ↔ f ∈ NAEEUThreeSAT :=
  (padded_sat _).trans (JointFixed.to_joint_fixed_exact f)

def AllFixedLanguage : Set Formula := {f | AllFixed f ∧ f.NAESatisfiable}

def flags (f : Formula) : Bool :=
  EUThreeSAT.syntaxCheck f && ((reduceWith .firstSecond f == f) &&
    ((reduceWith .firstThird f == f) && (reduceWith .secondThird f == f)))

theorem flags_exact (f : Formula) : flags f = true ↔ AllFixed f := by
  simp only [flags,AllFixed,Bool.and_eq_true,EUThreeSAT.syntaxCheck_iff,beq_iff_eq]
  constructor
  · rintro ⟨width,one,two,three⟩
    exact ⟨width,fun c => by cases c; exact one; exact two; exact three⟩
  · rintro ⟨width,fixed⟩
    exact ⟨width,fixed .firstSecond,fixed .firstThird,fixed .secondThird⟩

theorem flags_poly : ComputableInPolyTime flags C B :=
  bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck
    (bool_and' (beq (reduce_with_poly .firstSecond) id')
      (bool_and' (beq (reduce_with_poly .firstThird) id') (beq (reduce_with_poly .secondThird) id')))

theorem all_fixed_npComplete : NPComplete C AllFixedLanguage := by
  constructor
  · apply mem_NP_of_guard flags_poly NAESAT.mem_NP
    intro f
    change (AllFixed f ∧ f.NAESatisfiable) ↔ (flags f = true ∧ f.NAESatisfiable)
    rw [flags_exact]
  · apply NAEEUThreeSAT_npComplete.2.trans
    refine ⟨toAllFixed,to_all_fixed_poly,fun f => ?_⟩
    change f ∈ NAEEUThreeSAT ↔ AllFixed (toAllFixed f) ∧ (toAllFixed f).NAESatisfiable
    rw [and_iff_right (to_all_fixed_promise f),to_all_fixed_exact]

theorem P_eq_NP_if_all_fixed_decider (fallback : Formula → Bool)
    (time : ComputableInPolyTime fallback C B)
    (correct : ∀ f, AllFixed f → (fallback f = true ↔ f.NAESatisfiable))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  have decideSource : NAEEUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fallback ∘ toAllFixed,time.comp to_all_fixed_poly,fun f => ?_⟩
    exact ((correct _ (to_all_fixed_promise f)).trans (to_all_fixed_exact f)).symm
  exact NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P decideSource enc

private def rejectingCore : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)]]

private def acceptingCore : Formula := [(0,false),(1,true),(2,true)] :: rejectingCore.drop 1

theorem matched_controls :
    let positive := padded acceptingCore
    let negative := padded rejectingCore
    AllFixed positive ∧ AllFixed negative ∧ positive.map (List.map Prod.fst) = negative.map (List.map Prod.fst) ∧
      positive.NAESatisfiable ∧ ¬ negative.NAESatisfiable := by
  have widthPos := (EUThreeSAT.syntaxCheck_iff acceptingCore).mp (by decide)
  have widthNeg := (EUThreeSAT.syntaxCheck_iff rejectingCore).mp (by decide)
  have yes : acceptingCore.NAESatisfiable := ⟨fun _ => false,by decide⟩
  have no : ¬ rejectingCore.NAESatisfiable := by
    rintro ⟨a,model⟩
    cases z : a 0 <;> cases o : a 1 <;> cases t : a 2 <;>
      simp [rejectingCore,CNF.evalNAE,CNF.eval_cons,Clause.eval_cons,Literal.eval,z,o,t] at model
  exact ⟨padded_all_fixed widthPos,padded_all_fixed widthNeg,by decide,(padded_sat _).mpr yes,no ∘ (padded_sat _).mp⟩

#print axioms reduce_with_poly
#print axioms to_all_fixed_poly
#print axioms to_all_fixed_exact
#print axioms all_fixed_npComplete
#print axioms P_eq_NP_if_all_fixed_decider
#print axioms matched_controls

end CanonicalResidual.NAE.LowOccurrence.PrefixAutarky.PairChoices
