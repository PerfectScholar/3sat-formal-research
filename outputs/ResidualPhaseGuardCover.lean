import ResidualPhasePrimeBasis
import ResidualMonotoneGuardTable

/-! Exact pointwise CNF representations over a finite phase cut and a
globally unate exterior factor into independent guard covers for prime rows. -/
namespace CanonicalResidual.ProjectionWidth.GuardCover

open Cslib.Logic.PL Turing.MultiTapeTM
open BinarySubstitution (encCNF)
open PrimeBasis (Aligned deny deny_literal deny_holds deny_minimal_false deny_repair)
open WideAuxiliary.JointBoundary.GuardTable (Guard active forget rowGuard mem_rowGuard)

abbrev Context (cut : Finset Nat) := ↥cut → Bool

def phaseOf (cut : Finset Nat) (a : Nat → Bool) : Context cut := fun v => a v.val

def paste {cut : Finset Nat} (b : Context cut) (a : Nat → Bool) (v : Nat) : Bool :=
  if h : v ∈ cut then b ⟨v,h⟩ else a v

private theorem paste_on {cut : Finset Nat} (b : Context cut) (a : Nat → Bool)
    (v : ↥cut) : paste b a v.val = b v := by simp [paste,v.property]

private theorem paste_off {cut : Finset Nat} (b : Context cut) (a : Nat → Bool)
    {v : Nat} (off : v ∉ cut) : paste b a v = a v := by simp [paste,off]

@[simp] theorem phaseOf_paste {cut : Finset Nat} (b : Context cut) (a : Nat → Bool) :
    phaseOf cut (paste b a) = b := funext (paste_on b a)

def Model {cut : Finset Nat} (f : Context cut → Key) (a : Nat → Bool) : Prop :=
  Holds a (f (phaseOf cut a))

def Stable {cut : Finset Nat} (f : Context cut → Key) (sign : Nat → Bool) : Prop :=
  ∀ b, Aligned (f b) sign ∧ ∀ r ∈ f b, ∀ l ∈ r, l.1 ∉ cut

structure Piece (cut : Finset Nat) where
  body : Row
  guard : Guard cut
  deriving DecidableEq

def rowOf {cut : Finset Nat} (e : Piece cut) : Row :=
  e.body ∪ e.guard.image forget

noncomputable def compile {cut : Finset Nat} (es : List (Piece cut)) : CNF Nat :=
  es.map (fun e => (rowOf e).toList)

def Legal {cut : Finset Nat} (f : Context cut → Key) (e : Piece cut) : Prop :=
  ∀ b, active e.guard b → ∃ s ∈ minimal (f b), s ⊆ e.body

def Covers {cut : Finset Nat} (f : Context cut → Key) (es : List (Piece cut)) : Prop :=
  ∀ b r, r ∈ minimal (f b) → ∃ e ∈ es, e.body = r ∧ active e.guard b

theorem compile_exact {cut : Finset Nat} {f : Context cut → Key} {es : List (Piece cut)}
    (legal : ∀ e ∈ es, Legal f e) (cover : Covers f es) (a : Nat → Bool) :
    (compile es).eval a = true ↔ Model f a := by
  classical
  rw [Model,← holds_minimal]
  constructor
  · intro good r hr
    obtain ⟨e,he,same,on⟩ := cover _ _ hr
    have yes := (CNF.eval_eq_true_iff ..).mp good _ (List.mem_map_of_mem he)
    obtain ⟨l,hl,value⟩ := (Clause.eval_eq_true_iff ..).mp yes
    rcases Finset.mem_union.mp (Finset.mem_toList.mp hl) with body | guard
    · exact ⟨l,same ▸ body,value⟩
    · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp guard
      exact (on g hg value).elim
  · intro good
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hc
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases on : active e.guard (phaseOf cut a)
    · obtain ⟨s,hs,sub⟩ := legal e he _ on
      obtain ⟨l,hl,value⟩ := good s hs
      exact ⟨l,Finset.mem_toList.mpr (Finset.mem_union_left _ (sub hl)),value⟩
    · obtain ⟨g,missing⟩ := not_forall.mp on
      obtain ⟨hg,value⟩ := not_imp.mp missing
      exact ⟨forget g,Finset.mem_toList.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem forget hg)),
        not_not.mp value⟩

private theorem holds_agree {cut : Finset Nat} {f : Key} {a a' : Nat → Bool}
    (exterior : ∀ r ∈ f, ∀ l ∈ r, l.1 ∉ cut)
    (agree : ∀ v ∉ cut, a v = a' v) : Holds a f ↔ Holds a' f := by
  constructor
  · intro good r hr
    obtain ⟨l,hl,h⟩ := good r hr
    exact ⟨l,hl,(agree l.1 (exterior r hr l hl)).symm.trans h⟩
  · intro good r hr
    obtain ⟨l,hl,h⟩ := good r hr
    exact ⟨l,hl,(agree l.1 (exterior r hr l hl)).trans h⟩

private theorem paste_model {cut : Finset Nat} {f : Context cut → Key} {sign : Nat → Bool}
    (stable : Stable f sign) (b : Context cut) (a : Nat → Bool) :
    Model f (paste b a) ↔ Holds a (f b) := by
  unfold Model
  rw [phaseOf_paste]
  exact holds_agree (stable b).2 (fun _ off => paste_off b a off)

private def bodyOf (cut : Finset Nat) (sign : Nat → Bool) (c : Clause Nat) : Row :=
  (c.filter (fun l => decide (l.1 ∉ cut ∧ l.2 = sign l.1))).toFinset

private theorem mem_body {cut : Finset Nat} {sign : Nat → Bool} {c : Clause Nat} {l : Literal Nat} :
    l ∈ bodyOf cut sign c ↔ l ∈ c ∧ (l.1 ∉ cut ∧ l.2 = sign l.1) := by
  simp only [bodyOf,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]

private def extract (cut : Finset Nat) (sign : Nat → Bool) (c : Clause Nat) : Piece cut :=
  ⟨bodyOf cut sign c,rowGuard cut c⟩

private theorem rowOf_extract_subset (cut : Finset Nat) (sign : Nat → Bool) (c : Clause Nat) :
    (rowOf (extract cut sign c)).toList ⊆ c := by
  intro l hl
  rcases Finset.mem_union.mp (Finset.mem_toList.mp hl) with h | h
  · exact (mem_body.mp h).1
  · obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp h
    exact mem_rowGuard.mp hg

private theorem missed_lit {c : Clause Nat} {a : Nat → Bool} (bad : c.eval a = false)
    {l : Literal Nat} (hl : l ∈ c) : a l.1 ≠ l.2 := by
  intro hit
  exact Bool.false_ne_true (bad.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,hit⟩))

private theorem recovers_body {cut : Finset Nat} {f : Context cut → Key} {sign : Nat → Bool}
    (stable : Stable f sign) {g : CNF Nat} (exactRep : ∀ a, g.eval a = true ↔ Model f a)
    {b : Context cut} {r : Row} (hr : r ∈ minimal (f b)) {c : Clause Nat} (hc : c ∈ g)
    (bad : c.eval (paste b (deny sign r)) = false) : bodyOf cut sign c = r := by
  classical
  apply Finset.Subset.antisymm
  · intro l hl
    obtain ⟨lc,off,signed⟩ := mem_body.mp hl
    by_contra missing
    exact missed_lit bad lc ((paste_off b _ off).trans ((deny_literal signed).mpr missing))
  · intro l hl
    have off := (stable b).2 r (minimal_subset _ hr) l hl
    have signed := (stable b).1 r (minimal_subset _ hr) l hl
    let a := paste b (deny sign r)
    let repaired := Function.update a l.1 l.2
    have phase : phaseOf cut repaired = b := by
      funext v
      have different : v.val ≠ l.1 := fun same => off (same ▸ v.property)
      exact (Function.update_of_ne different ..).trans (paste_on b _ v)
    have agrees (v : Nat) (hv : v ∉ cut) :
        repaired v = Function.update (deny sign r) l.1 l.2 v := by
      by_cases same : v = l.1
      · subst v
        simp [repaired]
      · simp only [repaired,Function.update_of_ne same,a,paste_off b _ hv]
    have good : Model f repaired := by
      rw [Model,phase]
      exact (holds_agree (stable b).2 agrees).mpr (deny_repair (stable b).1 hr hl)
    have forced := BinaryBasis.required_literal bad
      ((CNF.eval_eq_true_iff ..).mp ((exactRep repaired).mpr good) c hc)
      (fun v diff => Function.update_of_ne diff ..)
    have value : paste b (deny sign r) l.1 = !l.2 := by
      rw [paste_off b _ off,deny,show (l.1,sign l.1) = l from Prod.ext rfl signed.symm,
        ite_eq_left hl,signed]
    exact mem_body.mpr ⟨by simpa only [value,Bool.not_not,Prod.mk.eta] using forced,off,signed⟩

private def relevant {cut : Finset Nat} (f : Context cut → Key) (sign : Nat → Bool)
    (c : Clause Nat) : Prop :=
  ∃ b, bodyOf cut sign c ∈ minimal (f b) ∧ c.eval (paste b (deny sign (bodyOf cut sign c))) = false

private noncomputable def retained {cut : Finset Nat} (f : Context cut → Key) (sign : Nat → Bool)
    (g : CNF Nat) : CNF Nat := by
  classical
  exact g.filter (fun c => decide (relevant f sign c))

private theorem mem_retained {cut : Finset Nat} {f : Context cut → Key} {sign : Nat → Bool}
    {g : CNF Nat} {c : Clause Nat} : c ∈ retained f sign g ↔ c ∈ g ∧ relevant f sign c := by
  classical
  simp only [retained,List.mem_filter,decide_eq_true_eq]

private theorem extract_legal {cut : Finset Nat} {f : Context cut → Key} {sign : Nat → Bool}
    (stable : Stable f sign) {g : CNF Nat} (exactRep : ∀ a, g.eval a = true ↔ Model f a)
    {c : Clause Nat} (hc : c ∈ retained f sign g) : Legal f (extract cut sign c) := by
  classical
  obtain ⟨listed,old,_,refuted⟩ := mem_retained.mp hc
  intro b guard
  by_contra none
  have yes : Holds (deny sign (bodyOf cut sign c)) (f b) := by
    rw [← holds_minimal]
    exact (deny_holds (fun r h => (stable b).1 r (minimal_subset _ h)) _).mpr
      (fun s hs sub => none ⟨s,hs,sub⟩)
  have all := (exactRep _).mpr ((paste_model stable b _).mpr yes)
  obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp all c listed)
  by_cases inside : l.1 ∈ cut
  · let t : ↥cut × Bool := (⟨l.1,inside⟩,l.2)
    exact guard t (mem_rowGuard.mpr hl) ((paste_on b _ t.1).symm.trans hit)
  · exact missed_lit refuted hl ((paste_off old _ inside).trans ((paste_off b _ inside).symm.trans hit))

private theorem extract_covers {cut : Finset Nat} {f : Context cut → Key} {sign : Nat → Bool}
    (stable : Stable f sign) {g : CNF Nat} (exactRep : ∀ a, g.eval a = true ↔ Model f a) :
    Covers f ((retained f sign g).map (extract cut sign)) := by
  classical
  intro b r hr
  let a := paste b (deny sign r)
  have no : g.eval a ≠ true := fun yes =>
    deny_minimal_false (stable b).1 hr ((paste_model stable b _).mp ((exactRep a).mp yes))
  obtain ⟨c,hc,bad⟩ : ∃ c ∈ g, c.eval a = false := by
    by_contra missing
    apply no ((CNF.eval_eq_true_iff ..).mpr ?_)
    intro c hc
    cases h : c.eval a with
    | false => exact (missing ⟨c,hc,h⟩).elim
    | true => rfl
  have body := recovers_body stable exactRep hr hc bad
  have chosen : c ∈ retained f sign g := mem_retained.mpr ⟨hc,b,body.symm ▸ hr,by rw [body]; exact bad⟩
  refine ⟨extract cut sign c,List.mem_map_of_mem chosen,body,?_⟩
  intro t ht hit
  exact missed_lit bad (mem_rowGuard.mp ht) ((paste_on b _ t.1).trans hit)

theorem normalize {cut : Finset Nat} {f : Context cut → Key} {sign : Nat → Bool}
    (stable : Stable f sign) {g : CNF Nat} (exactRep : ∀ a, g.eval a = true ↔ Model f a) :
    ∃ es : List (Piece cut),
      (∀ e ∈ es, Legal f e ∧ ∃ b, e.body ∈ minimal (f b) ∧ active e.guard b) ∧ Covers f es ∧
      (compile es).length ≤ g.length ∧ (encCNF (compile es)).length ≤ (encCNF g).length ∧
      ∀ e ∈ es, ∃ c ∈ g, (rowOf e).toList ⊆ c ∧ (rowOf e).card ≤ c.length := by
  classical
  let kept := retained f sign g
  let output := fun c => (rowOf (extract cut sign c)).toList
  have sub : kept.Sublist g := List.filter_sublist
  have fits (c : Clause Nat) (_ : c ∈ kept) :
      (BatchBinary.encRow (output c)).length ≤ (BatchBinary.encRow c).length := by
    obtain ⟨order,same,remaining⟩ := List.subperm_iff.mp
      ((Finset.nodup_toList _).subperm (rowOf_extract_subset cut sign c))
    exact (length_encList_sublist BatchBinary.encLit remaining).trans_eq
      ((same.flatMap_right (Turing.MultiTapeTM.frame ∘ BatchBinary.encLit)).length_eq)
  refine ⟨kept.map (extract cut sign),?_,extract_covers stable exactRep,?_,?_,?_⟩
  · intro e he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,b,needed,bad⟩ := mem_retained.mp hc
    refine ⟨extract_legal stable exactRep hc,b,needed,?_⟩
    intro t ht hit
    exact missed_lit bad (mem_rowGuard.mp ht) ((paste_on b _ t.1).trans hit)
  · simpa only [compile,List.length_map] using sub.length_le
  · simp only [compile,List.map_map]
    change (encCNF (kept.map output)).length ≤ (encCNF g).length
    exact (length_encList_map_le BatchBinary.encRow BatchBinary.encRow fits).trans
      (length_encList_sublist BatchBinary.encRow sub)
  · intro e he
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp he
    have inside := rowOf_extract_subset cut sign c
    refine ⟨c,sub.subset hc,inside,?_⟩
    simpa only [Finset.length_toList] using (Finset.nodup_toList _).length_le_of_subset inside

end CanonicalResidual.ProjectionWidth.GuardCover
