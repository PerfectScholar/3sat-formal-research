import ResidualUnitBankAdaptiveSharedGateMajorityPocketBoundaryCoverLowerNative

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Shortening (Lit Binary)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle encOracle build_poly)

set_option maxHeartbeats 1650000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev O := encOracle
private abbrev F := encRowInstance

theorem rows_poly : ComputableInPolyTime rows F C := by
  let E := encPair O (encPair C R)
  let ctx := fst E R
  have select := BoundaryCover.covers_poly.comp (ctx.fst'.prod (ctx.snd'.snd'.prod (snd E R)))
  have collect_ := filterWithInput (test := fun (p : Oracle × CNF Nat × Clause Nat) d => covers (p.1,p.2.2,d))
    (snd O (encPair C R)).fst' select
  have source := listAppend' (fst C R) (cons' (snd C R) (const []))
  have candidates := BoundaryCover.catalogue_poly.comp ((CNF.computableInPolyTime_distinctVars N).comp source)
  exact collect_.comp ((build_poly.comp (fst C R)).prod (candidates.prod (snd C R)))

def pinRows (d : Clause Nat) : CNF Nat := (pins d).map fun l => [l]

def counterCNF (q : RowInstance) : CNF Nat := (q.1 ++ rows q) ++ pinRows q.2

private theorem binary_exact (f : CNF Nat) : BinaryCells.binary f = true ↔ Binary f := by
  simp [BinaryCells.binary,List.all_eq_true]

private theorem pins_exact (a : Assignment) (r : Clause Nat) :
    (pinRows r).eval a = true ↔ r.eval a = false := by
  rw [BinaryClauseMinimum.false_iff_fits,CNF.eval_eq_true_iff]
  constructor
  · intro yes l used
    have unit := yes [l] (List.mem_map_of_mem used)
    obtain ⟨t,ht,good⟩ := (Clause.eval_eq_true_iff ..).mp unit
    obtain rfl := List.mem_singleton.mp ht
    exact good
  · intro yes d used
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp used
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_cons_self,yes l hl⟩

theorem counterCNF_sat (q : RowInstance) : (counterCNF q).Satisfiable ↔
    ∃ a : Assignment,q.1.eval a = true ∧ (rows q).eval a = true ∧ q.2.eval a = false := by
  simp only [CNF.Satisfiable,counterCNF,CNF.eval_append,Bool.and_eq_true,pins_exact]
  exact exists_congr (fun _ => and_assoc)

private theorem pinRows_poly : ComputableInPolyTime pinRows R C :=
  (map (cons' (id' (encIn := L)) (const []))).comp BoundaryCover.pins_poly

theorem counterCNF_poly : ComputableInPolyTime counterCNF F C :=
  listAppend' (listAppend' (fst C R) rows_poly) (pinRows_poly.comp (snd C R))

attribute [local irreducible] counterCNF BinaryCells.binary

def toSAT (q : RowInstance) : CNF Nat := if BinaryCells.binary q.1 then counterCNF q else [[]]

theorem toSAT_poly : ComputableInPolyTime toSAT F C := by
  unfold toSAT
  exact (BinaryCells.binary_poly.comp (fst C R)).ite counterCNF_poly (const [[]])

theorem toSAT_exact (q : RowInstance) : toSAT q ∈ SAT ↔ q ∈ Counterexample := by
  rw [mem_SAT]
  by_cases thin : BinaryCells.binary q.1 = true
  · have route : toSAT q = counterCNF q := by simp [toSAT,thin]
    rw [route,counterCNF_sat]
    exact (and_iff_right ((binary_exact q.1).mp thin)).symm
  · have wide : ¬ Binary q.1 := fun h => thin ((binary_exact q.1).mpr h)
    simp [toSAT,thin,Counterexample,wide,CNF.Satisfiable,CNF.eval_cons]

theorem counterexample_complete : NPComplete encRowInstance Counterexample := by
  have back : PolyTimeReducible F C Counterexample SAT := ⟨toSAT,toSAT_poly,fun q => (toSAT_exact q).symm⟩
  exact ⟨back.mem_NP CookLevin.SAT_npComplete.1,counterexample_hard⟩

theorem representable_iff_no {q : RowInstance} (thin : Binary q.1) :
    q ∈ Representable ↔ ¬ (counterCNF q).Satisfiable := by
  show (Binary q.1 ∧ _) ↔ _
  rw [and_iff_right thin,catalogue_representation thin,counterCNF_sat]
  constructor
  · rintro eq ⟨a,base,holds,off⟩
    exact Bool.false_ne_true (off.symm.trans ((eq a base).mp holds))
  · intro no a base
    constructor
    · intro learnedTrue
      by_contra off
      exact no ⟨a,base,learnedTrue,Bool.eq_false_iff.mpr off⟩
    · intro on
      have model : (q.1 ++ [q.2]).eval a = true := by simp [CNF.eval_append,CNF.eval_cons,base,on]
      exact (CNF.eval_eq_true_iff ..).mpr fun d used =>
        covers_sound thin (List.mem_filter.mp used).2 _ model

def failureToSAT (q : RowInstance) : CNF Nat := if BinaryCells.binary q.1 then counterCNF q else []

theorem failureToSAT_poly : ComputableInPolyTime failureToSAT F C := by
  unfold failureToSAT
  exact (BinaryCells.binary_poly.comp (fst C R)).ite counterCNF_poly (const [])

theorem failureToSAT_exact (q : RowInstance) : failureToSAT q ∈ SAT ↔ q ∉ Representable := by
  rw [mem_SAT]
  by_cases thin : BinaryCells.binary q.1 = true
  · simp [failureToSAT,thin,representable_iff_no ((binary_exact q.1).mp thin)]
  · have wide : ¬ Binary q.1 := fun h => thin ((binary_exact q.1).mpr h)
    simp [failureToSAT,thin,Representable,wide,CNF.Satisfiable]

theorem representable_complement_complete : NPComplete encRowInstance Representableᶜ := by
  have back : PolyTimeReducible F C Representableᶜ SAT :=
    ⟨failureToSAT,failureToSAT_poly,fun q => (failureToSAT_exact q).symm⟩
  have front : PolyTimeReducible C F SAT Representableᶜ :=
    ⟨compile,compile_poly,fun f => not_not.symm.trans (not_congr (compile_representable f).symm)⟩
  exact ⟨back.mem_NP CookLevin.SAT_npComplete.1,CookLevin.SAT_npComplete.2.trans front⟩

theorem representable_in_coNP : Representable ∈ coNP encRowInstance :=
  representable_complement_complete.1

theorem exact_decider_barrier (h : Representable ∈ P encRowInstance) {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc :=
  representable_complement_complete.P_eq_NP_of_mem_P (compl_mem_P h) enc

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.BoundaryCover.Realization
