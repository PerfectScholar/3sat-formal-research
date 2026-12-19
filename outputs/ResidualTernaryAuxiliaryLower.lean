import ResidualTernaryMixedRelation
import CslibFrontier.Logics.Propositional.CNF.Majority

/-! An isolated missing corner needs a nontrivial affine witness choice. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString

abbrev Vars (A : Type) := Coordinate ⊕ A
abbrev Assignment (A : Type) := Vars A → Bool

def On {A : Type} (a : Assignment A) (p : Point) : Prop :=
  ∀ i : Coordinate, a (.inl i) = reads p i

def Projects {A : Type} (es : AffineSystem (Vars A)) (g : CNF (Vars A)) (p : Point) : Prop :=
  ∃ a : Assignment A, On a p ∧ es.Holds a ∧ g.eval a = true

def OneMissing {A : Type} (es : AffineSystem (Vars A)) (g : CNF (Vars A)) (missing : Point) : Prop :=
  ∀ p, Projects es g p ↔ p ≠ missing

def Full {A : Type} (es : AffineSystem (Vars A)) : Prop := ∀ p, ∃ a : Assignment A, On a p ∧ es.Holds a

def Unique {A : Type} (es : AffineSystem (Vars A)) : Prop :=
  ∀ (p : Point) (a b : Assignment A), On a p → On b p → es.Holds a → es.Holds b → a = b

def Stable {A : Type} (es : AffineSystem (Vars A)) (v : Vars A) : Prop :=
  ∀ (p : Point) (a b : Assignment A), On a p → On b p → es.Holds a → es.Holds b → a v = b v

def addThree {V : Type} (a b c : V → Bool) (v : V) : Bool := a v + b v + c v

theorem affine_closed {V : Type} (es : AffineSystem V) {a b c : V → Bool}
    (ha : es.Holds a) (hb : es.Holds b) (hc : es.Holds c) : es.Holds (addThree a b c) := by
  intro e he
  have left := ha e he
  have mid := hb e he
  have right := hc e he
  change (e.vars.map a).sum = e.rhs at left
  change (e.vars.map b).sum = e.rhs at mid
  change (e.vars.map c).sum = e.rhs at right
  change (e.vars.map (fun v => a v + b v + c v)).sum = e.rhs
  rw [List.sum_map_add,List.sum_map_add,left,mid,right]
  cases e.rhs <;> rfl

theorem on_addThree {A : Type} {a b c : Assignment A} {p q r : Point}
    (ha : On a p) (hb : On b q) (hc : On c r) : On (addThree a b c) (combine p q r) := by
  intro i
  have atBit : reads (combine p q r) i = reads p i + reads q i + reads r i := by
    fin_cases i <;> rfl
  rw [addThree,atBit,ha i,hb i,hc i]

private theorem combine_cancel (x y z : Point) : combine x y z = z ↔ x = y := by
  revert x y z
  decide +kernel

private theorem bit_cancel (a b c : Bool) : a + b + c = c ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

private theorem on_corner (p : Point) :
    let x := toggle p 0
    let y := toggle p 1
    let z := toggle x 1
    x ≠ p ∧ y ≠ p ∧ z ≠ p ∧ combine x y z = p := by
  revert p
  decide +kernel

theorem affine_full_of_oneMissing {A : Type} {es : AffineSystem (Vars A)} {g : CNF (Vars A)} {missing : Point}
    (exact' : OneMissing es g missing) : Full es := by
  intro p
  by_cases different : p ≠ missing
  · obtain ⟨a,pa,ha,_⟩ := (exact' p).mpr different
    exact ⟨a,pa,ha⟩
  · have same : p = missing := Classical.not_not.mp different
    subst p
    obtain ⟨x,y,z,corner⟩ := on_corner missing
    obtain ⟨a,pa,ha,_⟩ := (exact' _).mpr x
    obtain ⟨b,pb,hb,_⟩ := (exact' _).mpr y
    obtain ⟨c,pc,hc,_⟩ := (exact' _).mpr z
    exact ⟨addThree a b c,corner ▸ on_addThree pa pb pc,affine_closed es ha hb hc⟩

theorem stable_from_one_fiber {A : Type} {es : AffineSystem (Vars A)} {p : Point} {a : Assignment A}
    (pa : On a p) (ha : es.Holds a) {v : Vars A}
    (fixed : ∀ b, On b p → es.Holds b → b v = a v) : Stable es v := by
  intro q b c pb pc hb hc
  have target : On (addThree b c a) p := by
    have h := on_addThree pb pc pa
    rwa [(combine_cancel q q p).mpr rfl] at h
  exact (bit_cancel _ _ _).mp (fixed _ target (affine_closed es hb hc ha))

theorem other_point_same_pair {A : Type} {es : AffineSystem (Vars A)} (full : Full es) {u v : Vars A}
    (hu : Stable es u) (hv : Stable es v) {p : Point} {a : Assignment A} (pa : On a p) (ha : es.Holds a) :
    ∃ q ≠ p, ∀ b, On b q → es.Holds b → b u = a u ∧ b v = a v := by
  classical
  choose lift liftOn liftAffine using full
  let observe (q : Point) := (lift q u,lift q v)
  have notInjective : ¬ Function.Injective observe := by
    intro inj
    have bound := Fintype.card_le_of_injective observe inj
    norm_num [Point,Fintype.card_prod] at bound
  have repeatKey : ∃ x y, observe x = observe y ∧ x ≠ y := by
    by_contra absent
    apply notInjective
    intro x y h
    exact Classical.not_not.mp (fun diff => absent ⟨x,y,h,diff⟩)
  obtain ⟨x,y,equal,apart⟩ := repeatKey
  refine ⟨combine x y p,fun h => apart ((combine_cancel x y p).mp h),?_⟩
  let w := addThree (lift x) (lift y) a
  have pw := on_addThree (liftOn x) (liftOn y) pa
  have hw := affine_closed es (liftAffine x) (liftAffine y) ha
  intro b pb hb
  have left : lift x u = lift y u := congrArg Prod.fst equal
  have right : lift x v = lift y v := congrArg Prod.snd equal
  refine ⟨(hu _ b w pb pw hb hw).trans ?_,(hv _ b w pb pw hb hw).trans ?_⟩
  · exact (bit_cancel _ _ _).mpr left
  · exact (bit_cancel _ _ _).mpr right

private theorem at_most_two_names {A : Type} {r : Clause (Vars A)} {P : Vars A → Prop} (short : r.length ≤ 2)
    (used : ∀ l ∈ r, P l.1) (fallback : P (.inl 0)) :
    ∃ u v : Vars A, P u ∧ P v ∧ ∀ l ∈ r, l.1 = u ∨ l.1 = v := by
  rcases r with _ | ⟨x,_ | ⟨y,rest⟩⟩
  · exact ⟨.inl 0,.inl 0,fallback,fallback,by simp⟩
  · exact ⟨x.1,x.1,used _ (by simp),used _ (by simp),by simp⟩
  · have empty : rest = [] := by simpa using short
    subst rest
    refine ⟨x.1,y.1,used _ (by simp),used _ (List.mem_cons_of_mem _ (by simp)),?_⟩
    intro l h
    rcases List.mem_cons.mp h with rfl | hit
    · exact Or.inl rfl
    · exact Or.inr (congrArg Prod.fst (List.mem_singleton.mp hit))

theorem no_unique_encoding {A : Type} {es : AffineSystem (Vars A)} {g : CNF (Vars A)} {p : Point}
    (short : ∀ r ∈ g, r.length ≤ 2) (single : Unique es) : ¬ OneMissing es g p := by
  intro exact'
  have full := affine_full_of_oneMissing exact'
  obtain ⟨a,pa,ha⟩ := full p
  have stable (v : Vars A) : Stable es v := fun q b c pb pc hb hc =>
    congrFun (single q b c pb pc hb hc) v
  have good : g.eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨u,v,su,sv,vars⟩ := at_most_two_names (short r hr) (fun l _ => stable l.1) (stable (.inl 0))
    obtain ⟨q,diff,readsSame⟩ := other_point_same_pair full su sv pa ha
    obtain ⟨b,pb,hb,sat⟩ := (exact' q).mpr diff
    have agree := readsSame b pb hb
    have same : r.eval b = r.eval a := Clause.eval_congr fun l hl => by
      rcases vars l hl with name | name
      · simpa only [name] using agree.1
      · simpa only [name] using agree.2
    exact same ▸ (CNF.eval_eq_true_iff ..).mp sat r hr
  exact (exact' p).mp ⟨a,pa,ha,good⟩ rfl

private theorem stable_of_clause_false {A : Type} {es : AffineSystem (Vars A)} {a : Assignment A}
    {p : Point} {r : Clause (Vars A)} (pa : On a p) (ha : es.Holds a)
    (rejects : ∀ b, On b p → es.Holds b → r.eval b ≠ true) {l : Literal (Vars A)} (hl : l ∈ r) :
    Stable es l.1 := by
  have different (b) (pb : On b p) (hb : es.Holds b) : b l.1 ≠ l.2 := by
    intro bit
    apply rejects b pb hb
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,bit⟩
  apply stable_from_one_fiber pa ha
  intro b pb hb
  have first := different b pb hb
  have second := different a pa ha
  generalize b l.1 = x at first ⊢
  generalize a l.1 = y at second ⊢
  generalize l.2 = sign at first second
  cases x <;> cases y <;> cases sign <;> simp_all

theorem no_at_most_one_clause {A : Type} {es : AffineSystem (Vars A)} {g : CNF (Vars A)} {p : Point}
    (short : ∀ r ∈ g, r.length ≤ 2) (budget : g.length ≤ 1) : ¬ OneMissing es g p := by
  intro exact'
  have full := affine_full_of_oneMissing exact'
  obtain ⟨a,pa,ha⟩ := full p
  cases g with
  | nil => exact (exact' p).mp ⟨a,pa,ha,by simp⟩ rfl
  | cons r rs =>
    have empty : rs = [] := by simpa using budget
    subst rs
    have rejects (b) (pb : On b p) (hb : es.Holds b) : r.eval b ≠ true := by
      intro sat
      exact (exact' p).mp ⟨b,pb,hb,by simpa using sat⟩ rfl
    have visible : Stable es (.inl 0) := fun q b c qb qc _ _ => (qb 0).trans (qc 0).symm
    obtain ⟨u,v,su,sv,vars⟩ := at_most_two_names (short r (by simp))
      (fun l hl => stable_of_clause_false pa ha rejects hl) visible
    obtain ⟨q,nqp,matching⟩ := other_point_same_pair full su sv pa ha
    obtain ⟨b,pb,hb,model⟩ := (exact' q).mpr nqp
    have agree := matching b pb hb
    have same : r.eval b = r.eval a := Clause.eval_congr fun l hl => by
      rcases vars l hl with name | name
      · simpa only [name] using agree.1
      · simpa only [name] using agree.2
    exact rejects a pa ha (same ▸ (by simpa using model))

theorem subsingleton_dichotomy {A : Type} [Subsingleton A] {es : AffineSystem (Vars A)} (full : Full es) :
    Unique es ∨ ∀ a : Assignment A, es.Holds a := by
  by_cases single : Unique es
  · exact Or.inl single
  · right
    unfold Unique at single
    push Not at single
    obtain ⟨p,b,c,pb,pc,hb,hc,diff⟩ := single
    have existsBit : ∃ v : Vars A, b v ≠ c v := by
      by_contra same
      apply diff
      exact funext fun v => Classical.not_not.mp (fun no => same ⟨v,no⟩)
    obtain ⟨v,whereDiff⟩ := existsBit
    have aux : ∃ i : A, b (.inr i) ≠ c (.inr i) := by
      cases v with
      | inl i => exact (whereDiff ((pb i).trans (pc i).symm)).elim
      | inr i => exact ⟨i,whereDiff⟩
    obtain ⟨i,flips⟩ := aux
    intro a
    let q : Point := (a (.inl 0),a (.inl 1),a (.inl 2))
    have aOn : On a q := by intro k; fin_cases k <;> rfl
    obtain ⟨w,pw,hw⟩ := full q
    by_cases matchBit : a (.inr i) = w (.inr i)
    · have same : a = w := by
        funext v
        cases v with
        | inl j => exact (aOn j).trans (pw j).symm
        | inr j => obtain rfl := Subsingleton.elim j i; exact matchBit
      exact same.symm ▸ hw
    · let other := addThree b c w
      have otherOn : On other q := (combine_cancel p p q).mpr rfl ▸ on_addThree pb pc pw
      have same : a = other := by
        funext v
        cases v with
        | inl j => exact (aOn j).trans (otherOn j).symm
        | inr j =>
          have ji := Subsingleton.elim j i
          subst j
          change a (.inr i) = b (.inr i) + c (.inr i) + w (.inr i)
          cases h₁ : a (.inr i) <;> cases h₂ : b (.inr i) <;> cases h₃ : c (.inr i) <;>
            cases h₄ : w (.inr i) <;> simp_all [Bool.add_eq_xor]
      exact same.symm ▸ affine_closed es hb hc hw

private theorem corner_neighbors (p : Point) (i : Coordinate) :
    toggle p i ≠ p := by
  revert p i
  decide +kernel

private theorem corner_median (p : Point) (i : Coordinate) :
    let x := reads (toggle p 0) i
    let y := reads (toggle p 1) i
    let z := reads (toggle p 2) i
    (x && y || y && z || z && x) = reads p i := by
  revert p i
  decide +kernel

theorem binary_majority_corner {A : Type} {g : CNF (Vars A)} (short : ∀ r ∈ g, r.length ≤ 2)
    {p : Point} {a b c : Assignment A} (pa : On a (toggle p 0)) (pb : On b (toggle p 1)) (pc : On c (toggle p 2))
    (ha : g.eval a = true) (hb : g.eval b = true) (hc : g.eval c = true) :
    On (median a b c) p ∧ g.eval (median a b c) = true := by
  refine ⟨?_,?_⟩
  · intro i
    unfold median
    rw [pa i,pb i,pc i]
    exact corner_median p i
  · exact (isPolymorphism_majority_iff _).mp (CNF.isPolymorphism_majority short) a ha b hb c hc

theorem no_at_most_one_aux {A : Type} [Subsingleton A] {es : AffineSystem (Vars A)} {g : CNF (Vars A)}
    {p : Point} (short : ∀ r ∈ g, r.length ≤ 2) : ¬ OneMissing es g p := by
  intro exact'
  rcases subsingleton_dichotomy (affine_full_of_oneMissing exact') with one | any
  · exact no_unique_encoding short one exact'
  · obtain ⟨a,pa,_,ha⟩ := (exact' _).mpr (corner_neighbors p 0)
    obtain ⟨b,pb,_,hb⟩ := (exact' _).mpr (corner_neighbors p 1)
    obtain ⟨c,pc,_,hc⟩ := (exact' _).mpr (corner_neighbors p 2)
    obtain ⟨on,model⟩ := binary_majority_corner short pa pb pc ha hb hc
    exact (exact' p).mp ⟨_,on,any _,model⟩ rfl

end CanonicalResidual.TernaryMixedRelation.Auxiliary
