import ResidualWidePairQuietBlocks

/-! Each quiet unit-free component has at most three names and two
clauses. Three pairwise incompatible literal choices would require three
distinct violated binary clauses in that same component. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

open Cslib.Logic.PL Finset DistinctSupports
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit letters)
open OneRowAbsorption (seed_model_iff)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.QuietFrame (Layout Touch)
open ChoiceMatching.Relations.Capacity (WedgeClosed)

set_option maxHeartbeats 2600000

theorem paste_component {g : CNF Nat} {x : Nat} {r s : Clause Nat}
    (layout : Layout g)
    (exactNames : ∀ v,Related g x v ↔ v ∈ support r ∪ support s)
    (only : ∀ t ∈ base g,(∃ v ∈ support t,Related g x v) → t = r ∨ t = s)
    {a : Nat → Bool} (first : r.eval a = true) (second : s.eval a = true) :
    ∃ out,(base g).eval out = true ∧ ∀ v ∈ support r ∪ support s,out v = a v := by
  obtain ⟨default,valid⟩ := base_model layout
  let out (v : Nat) := if v ∈ support r ∪ support s then a v else default v
  refine ⟨out,(CNF.eval_eq_true_iff ..).mpr ?_,fun _ here => ite_eq_left here⟩
  intro t ht
  by_cases touched : ∃ v ∈ support t,Related g x v
  · have yes : t.eval a = true := (only t ht touched).elim (fun eq => eq.symm ▸ first)
      (fun eq => eq.symm ▸ second)
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have inside : l.1 ∈ support r ∪ support s := by
      rcases only t ht touched with rfl | rfl
      · exact Finset.mem_union.mpr (.inl (support_mem.mpr ⟨l,hl,rfl⟩))
      · exact Finset.mem_union.mpr (.inr (support_mem.mpr ⟨l,hl,rfl⟩))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(ite_eq_left inside).trans value⟩
  · obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp valid t ht)
    have outside : l.1 ∉ support r ∪ support s :=
      fun inside => touched ⟨l.1,support_mem.mpr ⟨l,hl,rfl⟩,(exactNames l.1).mpr inside⟩
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(ite_eq_right outside).trans value⟩

private theorem seed_symm {g : CNF Nat} {a b : Lit} (yes : (a,b) ∈ (prepare g).2.2) :
    (b,a) ∈ (prepare g).2.2 := by
  obtain ⟨ha,hb,assign,model,left,right⟩ := seed_model_iff.mp yes
  exact seed_model_iff.mpr ⟨hb,ha,assign,model,right,left⟩

theorem seed_compat_iff {g : CNF Nat} (a b : Lit) (i j : Nat) :
    compat (prepare g).2.2 (i,a) (j,b) = true ↔ (a,b) ∈ (prepare g).2.2 := by
  simp only [compat,Bool.and_eq_true,List.contains_iff_mem]
  exact ⟨And.left,fun yes => ⟨yes,seed_symm yes⟩⟩

private theorem distinct_names_of_triangle {g : CNF Nat} (layout : Layout g) (noUnit : UnitFree g)
    {a b c : Lit} (ha : a ∈ letters (wideRows g)) (hb : b ∈ letters (wideRows g))
    (hc : c ∈ letters (wideRows g))
    (ab : (a,b) ∉ (prepare g).2.2) (ac : (a,c) ∉ (prepare g).2.2) (bc : (b,c) ∉ (prepare g).2.2) :
    a.1 ≠ b.1 := by
  intro names
  have diff : a.2 ≠ b.2 := by
    intro eq
    have lit : a = b := Prod.ext names eq
    subst b
    exact ab (seed_diagonal layout noUnit a ha)
  obtain ⟨_,_,assign,model,holds,_⟩ := seed_model_iff.mp (seed_diagonal layout noUnit c hc)
  by_cases holdsA : assign a.1 = a.2
  · exact ac (seed_model_iff.mpr ⟨ha,hc,assign,model,holdsA,holds⟩)
  · have holdsB : assign b.1 = b.2 := by
      rw [← names]
      cases aBit : a.2 <;> cases bBit : b.2 <;> cases value : assign a.1 <;> simp_all
    exact bc (seed_model_iff.mpr ⟨hb,hc,assign,model,holdsB,holds⟩)

private theorem at_most_three_names {g : CNF Nat} (layout : Layout g) (noUnit : UnitFree g)
    {r s : Clause Nat} (hr : r ∈ base g) (hs : s ∈ base g) (near : Near r s) :
    (support r ∪ support s).card ≤ 3 := by
  obtain ⟨x,y,rShape,_⟩ := base_two_distinct_names layout noUnit hr
  obtain ⟨p,q,sShape,_⟩ := base_two_distinct_names layout noUnit hs
  have twoR : (support r).card = 2 :=
    (layout.arity r (List.mem_filter.mp hr).1).symm.trans (by simp [rShape])
  have twoS : (support s).card = 2 :=
    (layout.arity s (List.mem_filter.mp hs).1).symm.trans (by simp [sShape])
  rcases near with rfl | ⟨v,vr,vs⟩
  · simp [twoR]
  · have share : 0 < (support r ∩ support s).card :=
      Finset.card_pos.mpr ⟨v,Finset.mem_inter.mpr ⟨vr,vs⟩⟩
    have eq := Finset.card_union_add_card_inter (support r) (support s)
    omega

private theorem differs_on_names_of_shared_failure {g : CNF Nat} (layout : Layout g)
    (noUnit : UnitFree g) {t : Clause Nat} (ht : t ∈ base g) {u : Finset Nat}
    (sub : support t ⊆ u) (small : u.card ≤ 3) {x y : Nat}
    (hx : x ∈ u) (hy : y ∈ u) (different : x ≠ y) {a b : Nat → Bool}
    (ax : a x ≠ b x) (ay : a y ≠ b y) (failA : t.eval a = false) (failB : t.eval b = false) : False := by
  have agrees (v : Nat) (seen : v ∈ support t) : a v = b v := by
    obtain ⟨l,hl,rfl⟩ := support_mem.mp seen
    have lFalse (m : Nat → Bool) (bad : t.eval m = false) : m l.1 ≠ l.2 :=
      fun eq => Bool.false_ne_true (bad.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,eq⟩))
    have vA := lFalse a failA
    have vB := lFalse b failB
    cases va : a l.1 <;> cases vb : b l.1 <;> cases bit : l.2 <;> simp_all
  have distinct : Disjoint (support t) {x,y} := by
    apply Finset.disjoint_left.mpr
    intro v hv inTwo
    rcases Finset.mem_insert.mp inTwo with eq | last
    · exact ax (eq ▸ agrees v hv)
    · exact ay ((Finset.mem_singleton.mp last) ▸ agrees v hv)
  have two : (support t).card = 2 := by
    obtain ⟨l,k,rfl,_⟩ := base_two_distinct_names layout noUnit ht
    exact (layout.arity _ (List.mem_filter.mp ht).1).symm
  have bound := (Finset.card_le_card (show support t ∪ {x,y} ⊆ u from
    Finset.union_subset sub (fun z hz => (Finset.mem_insert.mp hz).elim
      (fun eq => eq.symm ▸ hx) (fun hit => (Finset.mem_singleton.mp hit).symm ▸ hy)))).trans small
  rw [Finset.card_union_of_disjoint distinct,two,Finset.card_pair different] at bound
  omega

theorem seed_no_triangle {g : CNF Nat} (layout : Layout g) (noUnit : UnitFree g) :
    TriangleFree (prepare g).2.2 (wideRows g) := by
  classical
  intro a ha b hb c hc abInput acInput
  apply Bool.eq_true_of_not_eq_false
  intro bcInput
  have noAB : (a,b) ∉ (prepare g).2.2 := fun yes =>
    Bool.false_ne_true (abInput.symm.trans ((seed_compat_iff a b 0 0).mpr yes))
  have noAC : (a,c) ∉ (prepare g).2.2 := fun yes =>
    Bool.false_ne_true (acInput.symm.trans ((seed_compat_iff a c 0 0).mpr yes))
  have noBC : (b,c) ∉ (prepare g).2.2 := fun yes =>
    Bool.false_ne_true (bcInput.symm.trans ((seed_compat_iff b c 0 0).mpr yes))
  have ab := distinct_names_of_triangle layout noUnit ha hb hc noAB noAC noBC
  have ac := distinct_names_of_triangle layout noUnit ha hc hb noAC noAB (fun yes => noBC (seed_symm yes))
  have bc := distinct_names_of_triangle layout noUnit hb hc ha noBC (fun yes => noAB (seed_symm yes))
    (fun yes => noAC (seed_symm yes))
  have reachB : Related g a.1 b.1 := (classOf_exact layout _ _).mp
    (Classical.byContradiction (fun sep => noAB (seed_cross_class layout noUnit a ha b hb sep)))
  have reachC : Related g a.1 c.1 := (classOf_exact layout _ _).mp
    (Classical.byContradiction (fun sep => noAC (seed_cross_class layout noUnit a ha c hc sep)))
  obtain ⟨r,hr,ar⟩ : ∃ r ∈ base g,a.1 ∈ support r := by
    rcases reachB with eq | ⟨r,hr,_,_,_,ar,_⟩
    · exact (ab eq).elim
    · exact ⟨r,hr,ar⟩
  obtain ⟨s,hs,rs,cover,only⟩ := covered_component layout hr ar
  let u := support r ∪ support s
  have overA : a.1 ∈ u := Finset.mem_union.mpr (.inl ar)
  have overB : b.1 ∈ u := (cover _).mp reachB
  have overC : c.1 ∈ u := (cover _).mp reachC
  have small : u.card ≤ 3 := at_most_three_names layout noUnit hr hs rs
  have failRow (test : Nat → Bool) {l m : Lit} (hl : l ∈ letters (wideRows g)) (hm : m ∈ letters (wideRows g))
      (insideL : l.1 ∈ u) (insideM : m.1 ∈ u) (holdsL : test l.1 = l.2) (holdsM : test m.1 = m.2)
      (absent : (l,m) ∉ (prepare g).2.2) :
      ∃ t,t ∈ base g ∧ support t ⊆ u ∧ (t = r ∨ t = s) ∧ t.eval test = false := by
    have impossible (yr : r.eval test = true) (ys : s.eval test = true) : False := by
      obtain ⟨out,model,agrees⟩ := paste_component layout cover only yr ys
      exact absent (seed_model_iff.mpr ⟨hl,hm,out,model,
        (agrees _ insideL).trans holdsL,(agrees _ insideM).trans holdsM⟩)
    cases first : r.eval test with
    | false => exact ⟨r,hr,Finset.subset_union_left,.inl rfl,first⟩
    | true =>
      exact ⟨s,hs,Finset.subset_union_right,.inr rfl,Bool.eq_false_iff.mpr (impossible first)⟩
  let mk (aBit bBit cBit : Bool) (v : Nat) : Bool :=
    if v = a.1 then aBit else if v = b.1 then bBit else if v = c.1 then cBit else false
  have mkA (p q r : Bool) : mk p q r a.1 = p := by simp [mk]
  have mkB (p q r : Bool) : mk p q r b.1 = q := by simp [mk,ab.symm]
  have mkC (p q r : Bool) : mk p q r c.1 = r := by simp [mk,ac.symm,bc.symm]
  let testA := mk (!a.2) b.2 c.2
  let testB := mk a.2 (!b.2) c.2
  let testC := mk a.2 b.2 (!c.2)
  obtain ⟨tA,htA,inA,whichA,badA⟩ := failRow testA hb hc overB overC (mkB ..) (mkC ..) noBC
  obtain ⟨tB,htB,inB,whichB,badB⟩ := failRow testB ha hc overA overC (mkA ..) (mkC ..) noAC
  obtain ⟨tC,htC,inC,whichC,badC⟩ := failRow testC ha hb overA overB (mkA ..) (mkB ..) noAB
  have flips (p : Bool) : (!p) ≠ p := by cases p <;> decide
  have diffAB : tA ≠ tB := by
    intro eq
    exact differs_on_names_of_shared_failure layout noUnit htA inA small overA overB ab
      (by change mk _ _ _ a.1 ≠ mk _ _ _ a.1; rw [mkA,mkA]; exact flips _)
      (by change mk _ _ _ b.1 ≠ mk _ _ _ b.1; rw [mkB,mkB]; exact (flips _).symm)
      badA (eq ▸ badB)
  have diffAC : tA ≠ tC := by
    intro eq
    exact differs_on_names_of_shared_failure layout noUnit htA inA small overA overC ac
      (by change mk _ _ _ a.1 ≠ mk _ _ _ a.1; rw [mkA,mkA]; exact flips _)
      (by change mk _ _ _ c.1 ≠ mk _ _ _ c.1; rw [mkC,mkC]; exact (flips _).symm)
      badA (eq ▸ badC)
  have diffBC : tB ≠ tC := by
    intro eq
    exact differs_on_names_of_shared_failure layout noUnit htB inB small overB overC bc
      (by change mk _ _ _ b.1 ≠ mk _ _ _ b.1; rw [mkB,mkB]; exact flips _)
      (by change mk _ _ _ c.1 ≠ mk _ _ _ c.1; rw [mkC,mkC]; exact (flips _).symm)
      badB (eq ▸ badC)
  rcases whichA with rfl | rfl <;> rcases whichB with rfl | rfl <;> rcases whichC with rfl | rfl
  all_goals first | exact diffAB rfl | exact diffAC rfl | exact diffBC rfl

theorem inspect_declines_iff_quiet {g : CNF Nat} (layout : Layout g) (noUnit : UnitFree g)
    (width : ∀ r ∈ g,r.length ≤ 3) :
    inspect g = none ↔ ¬ WedgeClosed (compat (prepare g).2.2) (ChoicePair.options (wideRows g).zipIdx) :=
  inspect_declines_iff_of_separation (wide_menus_of_layout layout width) (base_model layout)
    (seed_cross_class layout noUnit) (seed_diagonal layout noUnit) (seed_no_triangle layout noUnit)

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

