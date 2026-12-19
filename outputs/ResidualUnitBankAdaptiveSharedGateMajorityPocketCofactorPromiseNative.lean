import ResidualUnitBankAdaptiveSharedGateMajorityPocketCofactorPromise

namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Promise

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 900000
attribute [local irreducible] ComputableInPolyTime

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBool

theorem plant_poly : ComputableInPolyTime plant C C := by
  have outside := PairProjection.outsideRows_poly.comp
    (PairEraseSemantic.raw_poly.prod (const PairEraseSemantic.pair))
  have suffix : ComputableInPolyTime PairEraseSemantic.guarded C C :=
    outside.of_enc_eq (fun f => congrArg C (PairEraseSemantic.outsideRows_raw f).symm)
  exact cons' (const (encOut := R) anchor) suffix

def promise (g : CNF Nat) : Prop := g.IsExactThreeDistinct ∧ anchor ∈ g ∧
  Shortening.step (cofactor g target) = cofactor g target ∧ rejects g target = false

theorem plant_promised {f : CNF Nat} (well : f.IsExactThreeDistinct) : promise (plant f) :=
  ⟨plant_shape well,List.mem_cons_self,cofactor_fixed well,cofactor_query_misses well⟩

def check (g : CNF Nat) : Bool :=
  EUThreeSAT.syntaxCheck g && (g.contains anchor &&
    ((Shortening.step (cofactor g target) == cofactor g target) && !rejects g target))

theorem check_exact (g : CNF Nat) : check g = true ↔ promise g := by
  simp [check,promise,EUThreeSAT.syntaxCheck_iff]

private theorem switched_poly : ComputableInPolyTime (fun g => cofactor g target) C C :=
  cofactor_poly.comp (id'.prod (const target))

theorem check_poly : ComputableInPolyTime check C B := by
  have fixed := beq (Shortening.step_poly.comp switched_poly) switched_poly
  have missed := bool_not.comp (rejects_poly.comp (id'.prod (const target)))
  exact bool_and' EUThreeSAT.computableInPolyTime_syntaxCheck
    (bool_and' (contains id' (const anchor)) (bool_and' fixed missed))

def reduce (f : CNF Nat) : CNF Nat :=
  if EUThreeSAT.syntaxCheck f then plant f else plant PairEraseSemantic.emptyCube

theorem reduce_poly : ComputableInPolyTime reduce C C :=
  EUThreeSAT.computableInPolyTime_syntaxCheck.ite plant_poly (const (plant PairEraseSemantic.emptyCube))

theorem reduce_promised (f : CNF Nat) : promise (reduce f) ∧ (reduce f).Satisfiable := by
  cases chosen : EUThreeSAT.syntaxCheck f
  · simpa [reduce,chosen] using And.intro (plant_promised PairEraseSemantic.emptyCube_width)
      (plant_sat PairEraseSemantic.emptyCube)
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp chosen
    simpa [reduce,chosen] using And.intro (plant_promised shape) (plant_sat f)

theorem reduce_exact (f : CNF Nat) : (cofactor (reduce f) target).Satisfiable ↔ f ∈ EUThreeSAT := by
  change (cofactor (reduce f) target).Satisfiable ↔ f.IsExactThreeDistinct ∧ f.Satisfiable
  cases chosen : EUThreeSAT.syntaxCheck f
  · have no : ¬ f.IsExactThreeDistinct := fun h =>
      Bool.false_ne_true (chosen.symm.trans ((EUThreeSAT.syntaxCheck_iff _).mpr h))
    simp [reduce,chosen,cofactor_sat_iff PairEraseSemantic.emptyCube_width,PairEraseSemantic.emptyCube_unsat,no]
  · have shape := (EUThreeSAT.syntaxCheck_iff f).mp chosen
    simp [reduce,chosen,shape,cofactor_sat_iff shape]

private theorem restrictList_width {g : CNF Nat} (short : ∀ c ∈ g,c.length ≤ 3) (ps : Clause Nat) :
    ∀ c ∈ g.restrictList ps,c.length ≤ 3 := by
  induction ps generalizing g with
  | nil => exact short
  | cons l rest ih =>
    rw [CNF.restrictList_cons]
    apply ih
    intro r hr
    obtain ⟨old,used,_,rfl⟩ := CNF.mem_restrict.mp hr
    exact (List.length_filter_le ..).trans (short old used)

def Extension : Set (CNF Nat) := {g | promise g ∧ (cofactor g target).Satisfiable}

private theorem promised_width {g : CNF Nat} (good : promise g) : ∀ c ∈ cofactor g target,c.length ≤ 3 :=
  restrictList_width (fun c used => by
    obtain ⟨x,y,z,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (good.1 c used)
    simp) (pins target)

theorem extension_np_complete : NPComplete C Extension := by
  have lower : PolyTimeReducible C C EUThreeSAT Extension :=
    ⟨reduce,reduce_poly,fun f => ((and_iff_right (reduce_promised f).1).trans (reduce_exact f)).symm⟩
  have upper : PolyTimeReducible C C Extension ThreeSAT := by
    refine ⟨fun g => if check g then cofactor g target else [[]],?_,?_⟩
    · exact check_poly.ite switched_poly (const [[]])
    · intro g
      change (promise g ∧ (cofactor g target).Satisfiable) ↔ _
      cases chosen : check g
      · have no : ¬ promise g := fun h => Bool.false_ne_true (chosen.symm.trans ((check_exact g).mpr h))
        simp [chosen,no,ThreeSAT,CNF.Satisfiable,CNF.eval_cons]
      · have good := (check_exact g).mp chosen
        simp only [chosen,ite_true]
        change (promise g ∧ (cofactor g target).Satisfiable) ↔
          (∀ c ∈ cofactor g target,c.length ≤ 3) ∧ (cofactor g target).Satisfiable
        exact ⟨fun h => ⟨promised_width good,h.2⟩,fun h => ⟨good,h.2⟩⟩
  exact ⟨upper.mem_NP ThreeSAT_npComplete.1,EUThreeSAT_npHard.trans lower⟩

def Refutation : Set (CNF Nat) := {g | promise g ∧ ¬ (cofactor g target).Satisfiable}

theorem refutation_coNP_complete : coNPComplete C Refutation := by
  classical
  have lower : PolyTimeReducible C C EUThreeSATᶜ Refutation := by
    refine ⟨reduce,reduce_poly,fun f => ?_⟩
    change f ∉ EUThreeSAT ↔ promise (reduce f) ∧ ¬ (cofactor (reduce f) target).Satisfiable
    simp [reduce_exact,(reduce_promised f).1]
  have upper : PolyTimeReducible C C Refutationᶜ ThreeSAT := by
    refine ⟨fun g => if check g then cofactor g target else [],check_poly.ite switched_poly (const []),?_⟩
    intro g
    change ¬ (promise g ∧ ¬ (cofactor g target).Satisfiable) ↔ _
    cases chosen : check g
    · have no : ¬ promise g := fun h => Bool.false_ne_true (chosen.symm.trans ((check_exact g).mpr h))
      simp [chosen,no,ThreeSAT,CNF.Satisfiable]
    · have good := (check_exact g).mp chosen
      simp only [chosen,ite_true]
      change (¬ (promise g ∧ ¬ (cofactor g target).Satisfiable)) ↔
        (∀ c ∈ cofactor g target,c.length ≤ 3) ∧ (cofactor g target).Satisfiable
      constructor
      · intro no
        exact ⟨promised_width good,Classical.byContradiction (fun miss => no ⟨good,miss⟩)⟩
      · rintro ⟨_,sat⟩ ⟨_,no⟩
        exact no sat
  exact ⟨mem_coNP.mpr (upper.mem_NP ThreeSAT_npComplete.1),EUThreeSAT_npHard.compl.trans lower⟩

theorem P_eq_NP_of_promised_refuter (ask : CNF Nat → Bool)
    (native : ComputableInPolyTime ask C B)
    (correct : ∀ g, promise g → g.Satisfiable → (ask g = true ↔ ¬ (cofactor g target).Satisfiable))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  have fast : EUThreeSAT ∈ P C := by
    refine mem_P.mpr ⟨fun f => !ask (reduce f),bool_not.comp (native.comp reduce_poly),?_⟩
    intro f
    have shaped := reduce_promised f
    have answers := correct (reduce f) shaped.1 shaped.2
    rw [reduce_exact] at answers
    cases h : ask (reduce f) <;> simp_all
  exact EUThreeSAT_npComplete.P_eq_NP_of_mem_P fast enc

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor.Promise
