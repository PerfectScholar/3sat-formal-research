import ResidualTwoTerminalNative
import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime

/-! Independent two-terminal regions can be projected together in native polynomial time. -/
namespace CanonicalResidual.ParallelProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Presentation := CNF Nat × List TwoTerminal.Region

def interiors (regions : List TwoTerminal.Region) : List Nat := regions.flatMap Prod.snd

theorem mem_interiors {regions : List TwoTerminal.Region} {v : Nat} :
    v ∈ interiors regions ↔ ∃ q ∈ regions, v ∈ q.2 := List.mem_flatMap

structure Valid (k : Nat) (p : Presentation) : Prop where
  allowed : ∀ q ∈ p.2, TwoTerminal.Allowed p.1 k q.1 q.2
  disjoint : ∀ q ∈ p.2, ∀ r ∈ p.2, q ≠ r → ∀ v ∈ q.2, v ∉ r.2
  endsOutside : ∀ q ∈ p.2, q.1.1 ∉ interiors p.2 ∧ q.1.2 ∉ interiors p.2

def project (k : Nat) (p : Presentation) : CNF Nat :=
  TwoTerminal.outsideRows p.1 (interiors p.2) ++
    p.2.flatMap fun q => TwoTerminal.summary k p.1 q.1 q.2

theorem project_eval (k : Nat) (p : Presentation) (a : Nat → Bool) :
    (project k p).eval a = true ↔ (TwoTerminal.outsideRows p.1 (interiors p.2)).eval a = true ∧
      ∀ q ∈ p.2, (TwoTerminal.summary k p.1 q.1 q.2).eval a = true := by
  rw [project,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff]

theorem project_exact {k : Nat} {p : Presentation} (valid : Valid k p) (a : Nat → Bool) :
    (project k p).eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v ∉ interiors p.2, b v = a v) ∧ p.1.eval b = true := by
  classical
  rw [project_eval]
  constructor
  · rintro ⟨core,phases⟩
    have existsModel (q : TwoTerminal.Region) (listed : q ∈ p.2) :
        ∃ b : Nat → Bool, (∀ v ∉ q.2, b v = a v) ∧ (TwoTerminal.localRows p.1 q.2).eval b = true :=
      (TwoTerminal.summary_exact (valid.allowed q listed) a).mp (phases q listed)
    let model (q : TwoTerminal.Region) := if listed : q ∈ p.2 then Classical.choose (existsModel q listed) else a
    have onModel (q : TwoTerminal.Region) (listed : q ∈ p.2) :
        (∀ v ∉ q.2, model q v = a v) ∧ (TwoTerminal.localRows p.1 q.2).eval (model q) = true := by
      simpa only [model,dite_eq_left listed] using Classical.choose_spec (existsModel q listed)
    let w (v : Nat) := if used : ∃ q ∈ p.2, v ∈ q.2 then model (Classical.choose used) v else a v
    have outside (v : Nat) (off : v ∉ interiors p.2) : w v = a v :=
      dite_eq_right (fun used => off (mem_interiors.mpr used))
    have inside (q : TwoTerminal.Region) (listed : q ∈ p.2) (v : Nat) (on : v ∈ q.2) : w v = model q v := by
      have witness : ∃ r ∈ p.2, v ∈ r.2 := ⟨q,listed,on⟩
      have membership := Classical.choose_spec witness
      have same : Classical.choose witness = q := by
        by_contra different
        exact valid.disjoint _ membership.1 q listed different v membership.2 on
      simp only [w,dite_eq_left witness,same]
    refine ⟨w,outside,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r inF
    by_cases touched : ∃ l ∈ r, l.1 ∈ interiors p.2
    · obtain ⟨l,used,vUsed⟩ := touched
      obtain ⟨q,listed,on⟩ := mem_interiors.mp vUsed
      have belongs := TwoTerminal.mem_local.mpr ⟨inF,l,used,on⟩
      have row := (CNF.eval_eq_true_iff ..).mp (onModel q listed).2 r belongs
      obtain ⟨lit,present,hit⟩ := (Clause.eval_eq_true_iff ..).mp row
      have close := (valid.allowed q listed).2.2.2.2.2.2 r belongs lit present
      have agrees : w lit.1 = model q lit.1 := by
        rcases close with within | onLeft | onRight
        · exact inside q listed _ within
        · have off := onLeft.symm ▸ (valid.endsOutside q listed).1
          exact (outside _ off).trans ((onModel q listed).1 _ (fun h => off (mem_interiors.mpr ⟨q,listed,h⟩))).symm
        · have off := onRight.symm ▸ (valid.endsOutside q listed).2
          exact (outside _ off).trans ((onModel q listed).1 _ (fun h => off (mem_interiors.mpr ⟨q,listed,h⟩))).symm
      exact (Clause.eval_eq_true_iff ..).mpr ⟨lit,present,agrees.trans hit⟩
    · have belongs := TwoTerminal.mem_outside.mpr ⟨inF,fun l used has => touched ⟨l,used,has⟩⟩
      obtain ⟨lit,present,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp core r belongs)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨lit,present,
        (outside _ ((TwoTerminal.mem_outside.mp belongs).2 _ present)).trans hit⟩
  · rintro ⟨b,agrees,models⟩
    refine ⟨(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
    · intro r listed
      obtain ⟨inF,off⟩ := TwoTerminal.mem_outside.mp listed
      obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp models r inF)
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(agrees _ (off l used)).symm.trans hit⟩
    · intro q listed
      let w (v : Nat) := if v ∈ q.2 then b v else a v
      refine (TwoTerminal.summary_exact (valid.allowed q listed) a).mpr
        ⟨w,fun v off => ite_eq_right off,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r belongs
      obtain ⟨l,used,hit⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp models r (TwoTerminal.mem_local.mp belongs).1)
      have close := (valid.allowed q listed).2.2.2.2.2.2 r belongs l used
      have same : w l.1 = b l.1 := by
        rcases close with within | onLeft | onRight
        · exact ite_eq_left within
        · have off := onLeft.symm ▸ (valid.endsOutside q listed).1
          exact (ite_eq_right (fun h => off (mem_interiors.mpr ⟨q,listed,h⟩))).trans (agrees _ off).symm
        · have off := onRight.symm ▸ (valid.endsOutside q listed).2
          exact (ite_eq_right (fun h => off (mem_interiors.mpr ⟨q,listed,h⟩))).trans (agrees _ off).symm
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,same.trans hit⟩

theorem project_width {k : Nat} {p : Presentation}
    (core : ∀ r ∈ TwoTerminal.outsideRows p.1 (interiors p.2), r.length ≤ 2) :
    ∀ r ∈ project k p, r.length ≤ 2 := by
  intro r listed
  rcases List.mem_append.mp listed with old | emitted
  · exact core r old
  · obtain ⟨q,_,found⟩ := List.mem_flatMap.mp emitted
    obtain ⟨bits,rfl⟩ := TwoTerminal.summary_row found
    exact le_rfl

theorem project_length (k : Nat) (p : Presentation) :
    (project k p).length ≤ (TwoTerminal.outsideRows p.1 (interiors p.2)).length + 4*p.2.length := by
  have each (q : TwoTerminal.Region) : (TwoTerminal.summary k p.1 q.1 q.2).length ≤ 4 := by
    unfold TwoTerminal.summary
    rw [List.length_map]
    exact List.length_filter_le ..
  have count (regions : List TwoTerminal.Region) :
      (regions.flatMap fun q => TwoTerminal.summary k p.1 q.1 q.2).length ≤ 4*regions.length := by
    induction regions with
    | nil => simp
    | cons q qs ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
      have h := each q
      omega
  rw [project,List.length_append]
  exact Nat.add_le_add_left (count p.2) _

def decideBinary (k : Nat) (p : Presentation) : Bool := TwoSAT.solve (project k p)

theorem decideBinary_correct {k : Nat} {p : Presentation} (valid : Valid k p)
    (core : ∀ r ∈ TwoTerminal.outsideRows p.1 (interiors p.2), r.length ≤ 2) :
    decideBinary k p = true ↔ p.1.Satisfiable := by
  change TwoSAT.solve (project k p) = true ↔ _
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  refine (and_iff_right (project_width core)).trans ?_
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,_,yes⟩ := (project_exact valid a).mp model
    exact ⟨b,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(project_exact valid a).mpr ⟨a,fun _ _ => rfl,model⟩⟩

private abbrev encNames := encList encNat
private abbrev encRegion := encPair (encPair encNat encNat) encNames
abbrev encPresentation : Presentation ↪ List Bool := encPair encCNF (encList encRegion)

theorem interiors_poly : ComputableInPolyTime interiors (encList encRegion) encNames := by
  change ComputableInPolyTime (fun qs : List TwoTerminal.Region => qs.flatMap (fun q => q.2)) (encList encRegion) encNames
  simpa only [Function.comp_def,List.flatten_eq_flatMap,List.flatMap_map,id_eq] using
    (flatten encNat).comp (ComputableInPolyTime.map (snd (encPair encNat encNat) encNames))

theorem project_poly (k : Nat) : ComputableInPolyTime (project k) encPresentation encCNF := by
  let source := fst encCNF (encList encRegion)
  let regions := snd encCNF (encList encRegion)
  have core := TwoTerminal.outsideRows_poly.comp (source.prod (interiors_poly.comp regions))
  have emitOne : ComputableInPolyTime (fun p : Presentation × TwoTerminal.Region =>
      TwoTerminal.summary k p.1.1 p.2.1 p.2.2) (encPair encPresentation encRegion) (encList BatchBinary.encRow) :=
    (TwoTerminal.summary_poly k).comp ((fst encPresentation encRegion).fst'.prod (snd encPresentation encRegion))
  have emit : ComputableInPolyTime (fun p : Presentation =>
      p.2.flatMap (fun q => TwoTerminal.summary k p.1 q.1 q.2)) encPresentation encCNF :=
    flatMapWithInput (f := fun (p : Presentation) q => TwoTerminal.summary k p.1 q.1 q.2) regions emitOne
  exact listAppend' core emit

theorem decideBinary_poly (k : Nat) : ComputableInPolyTime (decideBinary k) encPresentation encBool :=
  TwoSAT.computableInPolyTime_solve.comp (project_poly k)

private def apart (q r : TwoTerminal.Region) : Bool :=
  q == r || q.2.all fun v => !(r.2.contains v)

private def endsFree (inside : List Nat) (q : TwoTerminal.Region) : Bool :=
  !(inside.contains q.1.1) && !(inside.contains q.1.2)

def layoutUsing (test : CNF Nat → TwoTerminal.Region → Bool) (p : Presentation) : Bool :=
  let inside := interiors p.2
  p.2.all fun q => (test p.1 q && endsFree inside q) && p.2.all (apart q)

def layoutOK (k : Nat) (p : Presentation) : Bool := layoutUsing (TwoTerminal.valid k) p

def openLayout (p : Presentation) : Bool := layoutUsing (TwoTerminal.checkLayout true) p

private theorem layoutUsing_iff (test : CNF Nat → TwoTerminal.Region → Bool) (k : Nat) (p : Presentation)
    (equiv : ∀ q ∈ p.2, test p.1 q = true ↔ TwoTerminal.Allowed p.1 k q.1 q.2) :
    layoutUsing test p = true ↔ Valid k p := by
  have e (q : TwoTerminal.Region) : endsFree (interiors p.2) q = true ↔
      q.1.1 ∉ interiors p.2 ∧ q.1.2 ∉ interiors p.2 := by simp [endsFree]
  have sep (q r : TwoTerminal.Region) : apart q r = true ↔ q = r ∨ ∀ v ∈ q.2, v ∉ r.2 := by
    simp [apart,List.all_eq_true]
  simp only [layoutUsing,List.all_eq_true,Bool.and_eq_true,e,sep]
  constructor
  · intro good
    refine ⟨fun q h => (equiv q h).mp (good q h).1.1,?_,fun q h => (good q h).1.2⟩
    intro q onQ r onR different
    exact ((good q onQ).2 r onR).resolve_left different
  · intro good q onQ
    refine ⟨⟨(equiv q onQ).mpr (good.allowed q onQ),good.endsOutside q onQ⟩,fun r onR => ?_⟩
    by_cases equal : q = r
    · exact Or.inl equal
    · exact Or.inr (good.disjoint q onQ r onR equal)

theorem layoutOK_iff (k : Nat) (p : Presentation) : layoutOK k p = true ↔ Valid k p :=
  layoutUsing_iff (TwoTerminal.valid k) k p (fun q _ => TwoTerminal.valid_iff k p.1 q)

theorem openLayout_iff (p : Presentation) : openLayout p = true ↔ Valid (interiors p.2).length p := by
  apply layoutUsing_iff
  intro q listed
  rw [TwoTerminal.checkLayout_iff]
  have each (regions : List TwoTerminal.Region) (written : q ∈ regions) : q.2.length ≤ (interiors regions).length := by
    induction regions with
    | nil => simp at written
    | cons r regions ih =>
      change q.2.length ≤ (r.2 ++ interiors regions).length
      rw [List.length_append]
      rcases List.mem_cons.mp written with rfl | later
      · omega
      · exact (ih later).trans (by omega)
  have size := each p.2 listed
  simp only [TwoTerminal.Allowed,size,le_refl,true_and]

private theorem apart_poly : ComputableInPolyTime (fun p : TwoTerminal.Region × TwoTerminal.Region => apart p.1 p.2)
    (encPair encRegion encRegion) encBool := by
  let enc := encPair encRegion encRegion
  let q := fst encRegion encRegion
  let r := snd encRegion encRegion
  have disjoint := allWithInput (test := fun (p : TwoTerminal.Region × TwoTerminal.Region) v => !(p.2.2.contains v))
    q.snd' (bool_not.comp (contains ((fst enc encNat).snd'.snd') (snd enc encNat)))
  exact bool_or' (beq q r) disjoint

private theorem endsFree_poly : ComputableInPolyTime (fun p : List Nat × TwoTerminal.Region => endsFree p.1 p.2)
    (encPair encNames encRegion) encBool := by
  let inside := fst encNames encRegion
  let ends := (snd encNames encRegion).fst'
  exact bool_and' (bool_not.comp (contains inside ends.fst')) (bool_not.comp (contains inside ends.snd'))

private theorem layoutUsing_poly {test : CNF Nat → TwoTerminal.Region → Bool}
    (testPoly : ComputableInPolyTime (fun p : CNF Nat × TwoTerminal.Region => test p.1 p.2)
      (encPair encCNF encRegion) encBool) : ComputableInPolyTime (layoutUsing test) encPresentation encBool := by
  let state := fst encPresentation encRegion
  let q := snd encPresentation encRegion
  let encListRegion := encList encRegion
  let encPairRegion := encPair encListRegion encRegion
  have separate : ComputableInPolyTime (fun p : List TwoTerminal.Region × TwoTerminal.Region => p.1.all (apart p.2))
      encPairRegion encBool := by
    exact allWithInput (fst encListRegion encRegion)
      (apart_poly.comp ((fst encPairRegion encRegion).snd'.prod (snd encPairRegion encRegion)))
  have allowed := testPoly.comp (state.fst'.prod q)
  have ends := endsFree_poly.comp ((interiors_poly.comp state.snd').prod q)
  have others := separate.comp (state.snd'.prod q)
  exact allWithInput (snd encCNF encListRegion) (bool_and' (bool_and' allowed ends) others)

theorem layoutOK_poly (k : Nat) : ComputableInPolyTime (layoutOK k) encPresentation encBool :=
  layoutUsing_poly (TwoTerminal.valid_poly k)

theorem openLayout_poly : ComputableInPolyTime openLayout encPresentation encBool :=
  layoutUsing_poly TwoTerminal.checkLayout_poly

def tryBinary (k : Nat) (p : Presentation) : Option Bool :=
  if layoutOK k p && (TwoTerminal.outsideRows p.1 (interiors p.2)).all (fun r => decide (r.length ≤ 2)) then
    some (decideBinary k p)
  else none

theorem tryBinary_sound {k : Nat} {p : Presentation} {b : Bool} (answer : tryBinary k p = some b) :
    b = true ↔ p.1.Satisfiable := by
  generalize h : (layoutOK k p && (TwoTerminal.outsideRows p.1 (interiors p.2)).all
    (fun r => decide (r.length ≤ 2))) = ready
  cases ready
  · simp [tryBinary,h] at answer
  · have ready := h
    rw [Bool.and_eq_true] at ready
    have valid := (layoutOK_iff k p).mp ready.1
    have width : ∀ r ∈ TwoTerminal.outsideRows p.1 (interiors p.2), r.length ≤ 2 := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using ready.2
    have same : decideBinary k p = b := by simpa [tryBinary,h] using answer
    rw [← same,decideBinary_correct valid width]

theorem tryBinary_poly (k : Nat) : ComputableInPolyTime (tryBinary k) encPresentation (encOption encBool) := by
  let source := fst encCNF (encList encRegion)
  let regions := snd encCNF (encList encRegion)
  have core := TwoTerminal.outsideRows_poly.comp (source.prod (interiors_poly.comp regions))
  have binary := (computableInPolyTime_all_length_le 2).comp core
  exact (bool_and' (layoutOK_poly k) binary).ite ((optionSome encBool).comp (decideBinary_poly k)) (const none)

end CanonicalResidual.ParallelProjection

#print axioms CanonicalResidual.ParallelProjection.project_exact
#print axioms CanonicalResidual.ParallelProjection.project_length
#print axioms CanonicalResidual.ParallelProjection.decideBinary_correct
#print axioms CanonicalResidual.ParallelProjection.decideBinary_poly
#print axioms CanonicalResidual.ParallelProjection.tryBinary_sound
#print axioms CanonicalResidual.ParallelProjection.tryBinary_poly
