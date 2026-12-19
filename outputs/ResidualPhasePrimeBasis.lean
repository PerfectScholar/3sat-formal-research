import ResidualResolution
import ResidualPhaseGuardedMinimumCost

namespace CanonicalResidual.ProjectionWidth.PrimeBasis

open Cslib.Logic.PL Turing.MultiTapeTM
open BinarySubstitution (encCNF)

def Aligned (f : Key) (sign : Nat → Bool) : Prop :=
  ∀ r ∈ f, ∀ l ∈ r, l.2 = sign l.1

def crossing (left right : Key) : Key := left.biUnion fun r => right.image (r ∪ ·)

theorem in_crossing {left right : Key} {c : Row} :
    c ∈ crossing left right ↔ ∃ r ∈ left, ∃ s ∈ right, r ∪ s = c := by
  simp only [crossing,Finset.mem_biUnion,Finset.mem_image]

theorem crossing_holds (left right : Key) (a : Nat → Bool) :
    Holds a (crossing left right) ↔ Holds a left ∨ Holds a right := by
  classical
  constructor
  · intro good
    by_cases leftGood : Holds a left
    · exact Or.inl leftGood
    · apply Or.inr
      intro s hs
      obtain ⟨r,bad⟩ := not_forall.mp leftGood
      obtain ⟨listed,missed⟩ := not_imp.mp bad
      obtain ⟨l,hl,yes⟩ := good _ (in_crossing.mpr ⟨r,listed,s,hs,rfl⟩)
      exact ⟨l,(Finset.mem_union.mp hl).resolve_left (fun hl => missed ⟨l,hl,yes⟩),yes⟩
  · rintro (good | good) c hc
    · obtain ⟨r,hr,s,hs,rfl⟩ := in_crossing.mp hc
      obtain ⟨l,hl,on⟩ := good r hr
      exact ⟨l,Finset.mem_union_left _ hl,on⟩
    · obtain ⟨r,hr,s,hs,rfl⟩ := in_crossing.mp hc
      obtain ⟨l,hl,on⟩ := good s hs
      exact ⟨l,Finset.mem_union_right _ hl,on⟩

theorem crossing_aligned {left right : Key} {sign : Nat → Bool}
    (first : Aligned left sign) (second : Aligned right sign) : Aligned (crossing left right) sign := by
  intro c hc l hl
  obtain ⟨r,hr,s,hs,rfl⟩ := in_crossing.mp hc
  exact (Finset.mem_union.mp hl).elim (first r hr l) (second s hs l)

noncomputable def emit (f : Key) : CNF Nat := f.toList.map Finset.toList

theorem emit_holds (f : Key) (a : Nat → Bool) : (emit f).eval a = true ↔ Holds a f := by
  simp only [emit,CNF.eval_map_eq_true_iff,Finset.mem_toList,Clause.eval_eq_true_iff,Holds]

theorem emit_rows (f : Key) : (emit f).length = f.card := by simp [emit]

theorem emit_width {f : Key} {k : Nat} (cap : ∀ r ∈ f, r.card ≤ k) : ∀ r ∈ emit f, r.length ≤ k := by
  intro r hr
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hr
  simpa only [Finset.length_toList] using cap c (Finset.mem_toList.mp hc)

theorem minimal_incomparable {f : Key} {r s : Row} (hr : r ∈ minimal f) (hs : s ∈ minimal f)
    (sub : r ⊆ s) : r = s := by
  by_contra different
  have strict : r ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨sub,different⟩
  exact (Finset.mem_filter.mp hs).2 ⟨r,minimal_subset _ hr,strict⟩

def deny (sign : Nat → Bool) (r : Row) (v : Nat) : Bool :=
  if (v,sign v) ∈ r then !sign v else sign v

theorem deny_literal {sign : Nat → Bool} {r : Row} {l : Literal Nat} (signed : l.2 = sign l.1) :
    deny sign r l.1 = l.2 ↔ l ∉ r := by
  have names : (l.1,sign l.1) = l := Prod.ext rfl signed.symm
  rw [deny,names,signed]
  by_cases h : l ∈ r <;> simp [h]

theorem deny_holds {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign) (s : Row) :
    Holds (deny sign s) f ↔ ∀ r ∈ f, ¬ r ⊆ s := by
  constructor
  · intro good r hr sub
    obtain ⟨l,hl,valid⟩ := good r hr
    exact (deny_literal (aligned r hr l hl)).mp valid (sub hl)
  · intro tests r hr
    obtain ⟨l,hl,off⟩ := Finset.not_subset.mp (tests r hr)
    exact ⟨l,hl,(deny_literal (aligned r hr l hl)).mpr off⟩

theorem deny_minimal_false {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign) {r : Row}
    (hr : r ∈ minimal f) : ¬ Holds (deny sign r) f := by
  intro good
  exact (deny_holds aligned r).mp good r (minimal_subset _ hr) (Finset.Subset.refl r)

private theorem deny_erase {sign : Nat → Bool} {r : Row} {l : Literal Nat} (signed : l.2 = sign l.1) :
    deny sign (r.erase l) = Function.update (deny sign r) l.1 l.2 := by
  funext n
  by_cases same : n = l.1
  · subst n
    rw [Function.update_self]
    exact (deny_literal signed).mpr (Finset.notMem_erase _ _)
  · have off : (n,sign n) ≠ l := fun eq => same (congrArg Prod.fst eq)
    simp [deny,Finset.mem_erase,off,Function.update_of_ne same]

theorem deny_repair {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign) {r : Row}
    (hr : r ∈ minimal f) {l : Literal Nat} (hl : l ∈ r) :
    Holds (Function.update (deny sign r) l.1 l.2) f := by
  rw [← deny_erase (aligned r (minimal_subset _ hr) l hl),← holds_minimal]
  apply (deny_holds (fun q h => aligned q (minimal_subset _ h)) _).mpr
  intro q hq sub
  have same := minimal_incomparable hq hr (sub.trans (Finset.erase_subset _ _))
  exact Finset.notMem_erase l r (sub (same.symm ▸ hl))

theorem forced_rows {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign) {g : CNF Nat}
    (models : ∀ a, g.eval a = true ↔ Holds a f) :
    ∃ choose : Row → Clause Nat, (↑(minimal f) : Set Row).InjOn choose ∧
      ∀ r ∈ minimal f, choose r ∈ g ∧ ∀ l ∈ r, l ∈ choose r := by
  classical
  have fails (r : Row) (hr : r ∈ minimal f) : ∃ c ∈ g, c.eval (deny sign r) = false := by
    have no : g.eval (deny sign r) ≠ true := fun yes => deny_minimal_false aligned hr ((models _).mp yes)
    obtain ⟨c,hc⟩ := not_forall.mp (mt (CNF.eval_eq_true_iff (deny sign r) g).mpr no)
    exact ⟨c,(not_imp.mp hc).1,Bool.eq_false_iff.mpr (not_imp.mp hc).2⟩
  let choose (r : Row) : Clause Nat := if hr : r ∈ minimal f then (fails r hr).choose else []
  have picked (r : Row) (hr : r ∈ minimal f) : choose r ∈ g ∧ (choose r).eval (deny sign r) = false := by
    simpa only [choose,dite_eq_left hr] using (fails r hr).choose_spec
  have carries (r : Row) (hr : r ∈ minimal f) (l : Literal Nat) (hl : l ∈ r) : l ∈ choose r := by
    have good := (models _).mpr (deny_repair aligned hr hl)
    have literal := BinaryBasis.required_literal (picked r hr).2
      ((CNF.eval_eq_true_iff ..).mp good _ (picked r hr).1) (fun v off => Function.update_of_ne off ..)
    have signOf := aligned r (minimal_subset _ hr) l hl
    have atFalse : deny sign r l.1 = !l.2 := by
      have address : (l.1,sign l.1) = l := Prod.ext rfl signOf.symm
      simp [deny,address,hl,signOf]
    simpa only [atFalse,Bool.not_not,Prod.mk.eta] using literal
  refine ⟨choose,?_,fun r hr => ⟨(picked r hr).1,carries r hr⟩⟩
  intro r hr s hs equal
  apply minimal_incomparable hr hs
  intro l hl
  by_contra off
  have trueLit := (deny_literal (aligned r (minimal_subset _ hr) l hl)).mpr off
  have here : l ∈ choose s := equal ▸ carries r hr l hl
  exact Bool.false_ne_true ((picked s hs).2.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,here,trueLit⟩))

theorem width_lower {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign) {g : CNF Nat}
    (models : ∀ a, g.eval a = true ↔ Holds a f) {r : Row} (hr : r ∈ minimal f) :
    ∃ c ∈ g, r.card ≤ c.length := by
  obtain ⟨choose,_,carries⟩ := forced_rows aligned models
  refine ⟨choose r,(carries r hr).1,?_⟩
  have included : r.toList ⊆ choose r := fun l hl => (carries r hr).2 l (Finset.mem_toList.mp hl)
  simpa only [Finset.length_toList] using (Finset.nodup_toList r).length_le_of_subset included

theorem count_lower {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign) {g : CNF Nat}
    (models : ∀ a, g.eval a = true ↔ Holds a f) : (minimal f).card ≤ g.length := by
  classical
  obtain ⟨choose,inj,tracks⟩ := forced_rows aligned models
  exact (Finset.card_le_card_of_injOn choose (fun r hr => List.mem_toFinset.mpr (tracks r hr).1 :
    Set.MapsTo choose ↑(minimal f) ↑g.toFinset) inj).trans (List.toFinset_card_le g)

theorem charges_map (rows : List Row) (a b : Row → Clause Nat)
    (fits : ∀ r ∈ rows, (BatchBinary.encRow (a r)).length ≤ (BatchBinary.encRow (b r)).length) :
    (encCNF (rows.map a)).length ≤ (encCNF (rows.map b)).length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have head := fits r List.mem_cons_self
    have tail := ih (fun s hs => fits s (List.mem_cons_of_mem _ hs))
    simp only [List.map_cons,encCNF,encList_cons,List.length_append,length_frame] at tail ⊢
    omega

theorem bits_lower {f : Key} {sign : Nat → Bool} (aligned : Aligned f sign) {g : CNF Nat}
    (models : ∀ a, g.eval a = true ↔ Holds a f) : (encCNF (emit (minimal f))).length ≤ (encCNF g).length := by
  classical
  obtain ⟨choose,inj,tracks⟩ := forced_rows aligned models
  have size (r : Row) (hr : r ∈ (minimal f).toList) :
      (BatchBinary.encRow r.toList).length ≤ (BatchBinary.encRow (choose r)).length := by
    have included : r.toList ⊆ choose r := fun l hl => (tracks r (Finset.mem_toList.mp hr)).2 l (Finset.mem_toList.mp hl)
    obtain ⟨order,same,sub⟩ := List.subperm_iff.mp ((Finset.nodup_toList r).subperm included)
    have equal : (BatchBinary.encRow order).length = (BatchBinary.encRow (choose r)).length :=
      (same.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encLit)).length_eq
    exact (length_encList_sublist BatchBinary.encLit sub).trans_eq equal
  let rows := (minimal f).toList
  have nodup : (rows.map choose).Nodup :=
    (List.nodup_map_iff_inj_on (Finset.nodup_toList _)).mpr
      (fun r hr s hs => inj (Finset.mem_toList.mp hr) (Finset.mem_toList.mp hs))
  have contained : rows.map choose ⊆ g := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    exact (tracks r (Finset.mem_toList.mp hr)).1
  obtain ⟨order,same,sub⟩ := List.subperm_iff.mp (nodup.subperm contained)
  have equal : (encCNF order).length = (encCNF g).length :=
    (same.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encRow)).length_eq
  exact (charges_map rows Finset.toList choose size).trans ((length_encList_sublist BatchBinary.encRow sub).trans_eq equal)

theorem pointwise_optimum {left right : Key} {sign : Nat → Bool}
    (first : Aligned left sign) (second : Aligned right sign) :
    let exact := emit (minimal (crossing left right))
    (∀ a, exact.eval a = true ↔ Holds a left ∨ Holds a right) ∧
      ∀ g : CNF Nat, (∀ a, g.eval a = true ↔ Holds a left ∨ Holds a right) →
        exact.length ≤ g.length ∧ (encCNF exact).length ≤ (encCNF g).length := by
  refine ⟨fun a => ((emit_holds _ a).trans (holds_minimal _ _)).trans (crossing_holds _ _ _),?_⟩
  intro g equivalent
  have alignment := crossing_aligned first second
  have models (a : Nat → Bool) := (equivalent a).trans (crossing_holds left right a).symm
  exact ⟨(emit_rows _).trans_le (count_lower alignment models),bits_lower alignment models⟩

theorem width_complete {left right : Key} {sign : Nat → Bool}
    (first : Aligned left sign) (second : Aligned right sign) (k : Nat) :
    (∀ r ∈ minimal (crossing left right), r.card ≤ k) ↔
      ∃ g : CNF Nat, (∀ r ∈ g, r.length ≤ k) ∧ ∀ a, g.eval a = true ↔ Holds a left ∨ Holds a right := by
  constructor
  · intro width
    exact ⟨_,emit_width width,(pointwise_optimum first second).1⟩
  · rintro ⟨g,width,exactRep⟩ r hr
    obtain ⟨c,hc,bound⟩ := width_lower (crossing_aligned first second)
      (fun a => (exactRep a).trans (crossing_holds left right a).symm) hr
    exact bound.trans (width c hc)

end CanonicalResidual.ProjectionWidth.PrimeBasis

#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.pointwise_optimum
#print axioms CanonicalResidual.ProjectionWidth.PrimeBasis.width_complete
