import ResidualQuarticBinaryReturn
import ResidualHornPairLinearBarrier
import ResidualTwoRowBinaryTwins

/-! Unit propagation absorbs the first layer of width-four resolvents at binary cuts. -/
namespace CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open BoundedInputResolution (opposite without join)
open ThreeLiteralClosure (alphabet ordered in_ordered)

set_option maxHeartbeats 350000

private def project (pins r : Clause Nat) : Clause Nat :=
  r.filter fun l => decide (l.1 ∉ pins.map Prod.fst)

private theorem mem_project {pins r : Clause Nat} {l : Lit} :
    l ∈ project pins r ↔ l ∈ r ∧ l.1 ∉ pins.map Prod.fst := by simp [project]

private theorem project_append (pins trail r : Clause Nat) :
    project (pins ++ trail) r = project trail (project pins r) := by
  simp only [project,List.filter_filter]
  apply List.filter_congr
  intro l _
  simp only [List.map_append,List.mem_append,not_or]
  by_cases p : l.1 ∈ pins.map Prod.fst <;> by_cases t : l.1 ∈ trail.map Prod.fst <;> simp [p,t]

private theorem ne_flip (b : Bool) : b ≠ !b := by cases b <;> decide

private theorem project_of_survives {f : CNF Nat} {pins d : Clause Nat}
    (live : d ∈ f.restrictList pins) : ∃ r ∈ f, d = project pins r := by
  simpa only [project,List.mem_toFinset] using HornPair.restrictList_view live

private theorem project_present {f : CNF Nat} {r pins : Clause Nat} (used : r ∈ f)
    (off : ∀ l ∈ pins, l ∉ r) : project pins r ∈ f.restrictList pins := by
  induction pins generalizing f r with
  | nil => simpa [project] using used
  | cons l ls ih =>
    let short := r.filter (· ≠ (l.1,!l.2))
    have survived : short ∈ f.restrict l.1 l.2 :=
      CNF.mem_restrict.mpr ⟨r,used,off l List.mem_cons_self,rfl⟩
    have one : short ∈ CNF.restrictList ([r] : CNF Nat) [l] :=
      CNF.mem_restrict.mpr ⟨r,List.mem_singleton_self _,off l List.mem_cons_self,rfl⟩
    obtain ⟨q,hq,equal⟩ := project_of_survives one
    have same := List.mem_singleton.mp hq
    subst q
    have combine : project ls short = project (l :: ls) r := by
      rw [equal]
      exact (project_append [l] ls r).symm
    have laterOff (t : Lit) (ht : t ∈ ls) : t ∉ short :=
      fun hs => off t (List.mem_cons_of_mem _ ht) (List.mem_filter.mp hs).1
    exact combine ▸ ih survived laterOff

private theorem project_false {a : Nat → Bool} {pins r : Clause Nat} (bad : r.eval a = false) :
    (project pins r).eval a = false :=
  (Clause.eval_eq_false_iff ..).mpr fun l hl =>
    (Clause.eval_eq_false_iff ..).mp bad l (mem_project.mp hl).1

private theorem pin_misses_false {a : Nat → Bool} {pins r : Clause Nat}
    (agrees : ∀ l ∈ pins, a l.1 = l.2) (bad : r.eval a = false) : ∀ l ∈ pins, l ∉ r :=
  fun l atPin atRow => (ne_flip l.2)
    ((agrees l atPin).symm.trans ((Clause.eval_eq_false_iff ..).mp bad l atRow))

private theorem unpinned_false_parent {f : CNF Nat} {r pins : Clause Nat} {a : Nat → Bool}
    (wide : r.length ≤ 3) (used : r ∈ f) (bad : r.eval a = false)
    (agrees : ∀ l ∈ pins, a l.1 = l.2)
    (smallModel : (HornHull.binaryPart (f.restrictList pins)).eval a = true) :
    ∀ l ∈ r, l.1 ∉ pins.map Prod.fst := by
  intro l hl named
  have shrunk : (project pins r).length < r.length := by
    exact List.length_filter_lt_length_iff_exists.mpr ⟨l,hl,by simp [named]⟩
  have live := project_present used (pin_misses_false agrees bad)
  have short : project pins r ∈ HornHull.binaryPart (f.restrictList pins) :=
    List.mem_filter.mpr ⟨live,decide_eq_true (show (project pins r).length ≤ 2 by omega)⟩
  exact Bool.false_ne_true ((project_false bad).symm.trans ((CNF.eval_eq_true_iff ..).mp smallModel _ short))

private theorem card_without_le {r : Clause Nat} {p : Lit} (used : p ∈ r) (wide : r.length ≤ 3) :
    (without p r).toFinset.card ≤ 2 := by
  have fewer : (without p r).length < r.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p,used,by simp⟩
  exact (List.toFinset_card_le _).trans (by omega)

private theorem join_toFinset (r s : Clause Nat) (p : Lit) :
    (join r s p).toFinset = (without p r).toFinset ∪ (without (opposite p) s).toFinset := by
  ext l
  simp [join]

private theorem ordered_nodup (f : CNF Nat) (r : Clause Nat) : (ordered (alphabet f) r).Nodup :=
  List.Nodup.filter _ (List.nodup_dedup _)

private theorem quartic_parents {f : CNF Nat} {q : Clause Nat}
    (wide : ∀ r ∈ f, r.length ≤ 3) (hq : q ∈ quartic f) :
    q.toFinset.card = 4 ∧ ∃ r ∈ f, ∃ s ∈ f, ∃ p : Lit, p ∈ r ∧ opposite p ∈ s ∧
      q.toFinset = (without p r).toFinset ∪ (without (opposite p) s).toFinset := by
  obtain ⟨size,c,found,rfl⟩ := mem_quartic.mp hq
  have card4 : (ordered (alphabet f) c).toFinset.card = 4 :=
    (List.toFinset_card_of_nodup (ordered_nodup f c)).trans size
  refine ⟨card4,?_⟩
  rcases List.mem_append.mp found with old | added
  · have sub : (ordered (alphabet f) c).toFinset ⊆ c.toFinset :=
      fun l hl => List.mem_toFinset.mpr (in_ordered.mp (List.mem_toFinset.mp hl)).2
    have upper := (Finset.card_le_card sub).trans ((List.toFinset_card_le c).trans (wide c old))
    omega
  · obtain ⟨r,hr,taken⟩ := List.mem_flatMap.mp added
    obtain ⟨s,hs,taken⟩ := List.mem_flatMap.mp taken
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp taken
    obtain ⟨pivot,other⟩ := List.mem_filter.mp hp
    refine ⟨r,hr,s,hs,p,pivot,List.contains_iff_mem.mp other,?_⟩
    rw [← join_toFinset]
    ext l
    simp only [List.mem_toFinset,in_ordered,and_iff_right_iff_imp]
    intro used
    rcases List.mem_append.mp used with left | right
    · exact ThreeLiteralClosure.alphabet_contains hr (List.mem_filter.mp left).1
    · exact ThreeLiteralClosure.alphabet_contains hs (List.mem_filter.mp right).1

private theorem force_unit {f : CNF Nat} {s pins : Clause Nat} {p : Lit}
    (used : s ∈ f) (atPivot : p ∈ s) (wide : s.length ≤ 3)
    (bodyCard : (without p s).toFinset.card = 2)
    (free : p.1 ∉ pins.map Prod.fst) (bodyFixed : ∀ l ∈ without p s, l.1 ∈ pins.map Prod.fst)
    (off : ∀ l ∈ pins, l ∉ s) : [p] ∈ f.restrictList pins := by
  have scope : s.toFinset = insert p (without p s).toFinset := by
    ext l
    simp only [List.mem_toFinset,Finset.mem_insert,without,List.mem_filter,bne_iff_ne]
    constructor
    · intro hl
      by_cases same : l = p
      · exact .inl same
      · exact .inr ⟨hl,same⟩
    · rintro (rfl | ⟨hl,_⟩)
      · exact atPivot
      · exact hl
  have notBody : p ∉ (without p s).toFinset := by simp [without]
  have exactCard : s.toFinset.card = 3 := by rw [scope,Finset.card_insert_of_notMem notBody,bodyCard]
  have length := List.toFinset_card_le s
  have unique : s.Nodup := Twin.BinaryConsequences.nodup_of_full_card (show s.toFinset.card = s.length by omega)
  have subset : ∀ l ∈ project pins s, l = p := by
    intro l hl
    by_contra away
    obtain ⟨hs,hp⟩ := mem_project.mp hl
    exact hp (bodyFixed l (List.mem_filter.mpr ⟨hs,bne_iff_ne.mpr away⟩))
  have projUnique : (project pins s).Nodup := List.Nodup.filter _ unique
  have there : p ∈ project pins s := mem_project.mpr ⟨atPivot,free⟩
  obtain ⟨l,ls,equal⟩ := List.exists_cons_of_ne_nil (show project pins s ≠ [] from fun h =>
    List.not_mem_nil (h ▸ there))
  have head := subset l (equal.symm ▸ List.mem_cons_self)
  subst l
  have tail : ls = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    have same := subset l (equal.symm ▸ List.mem_cons_of_mem _ hl)
    exact (List.nodup_cons.mp (equal ▸ projUnique)).1 (same ▸ hl)
  rw [tail] at equal
  exact equal ▸ project_present used off

private theorem sibling_unit {f : CNF Nat} {pins q r s : Clause Nat} {p t : Lit} {a : Nat → Bool}
    (hr : r ∈ f) (hs : s ∈ f) (hp : p ∈ r) (ht : t ∈ s) (matched : p.1 = t.1)
    (wide : ∀ c ∈ f, c.length ≤ 3)
    (quartic : q.toFinset.card = 4)
    (union : q.toFinset = (without p r).toFinset ∪ (without t s).toFinset)
    (short : (project pins q).length ≤ 2)
    (badParent : r.eval a = false) (badQuartic : q.eval a = false)
    (agrees : ∀ l ∈ pins, a l.1 = l.2)
    (model : (HornHull.binaryPart (f.restrictList pins)).eval a = true) :
    [t] ∈ f.restrictList pins := by
  let left := (without p r).toFinset
  let right := (without t s).toFinset
  have free := unpinned_false_parent (wide r hr) hr badParent agrees model
  have ceilingL : left.card ≤ 2 := card_without_le hp (wide r hr)
  have ceilingR : right.card ≤ 2 := card_without_le ht (wide s hs)
  have count := Finset.card_union_add_card_inter left right
  change (left ∪ right).card + (left ∩ right).card = _ at count
  have countUnion : (left ∪ right).card = 4 := union ▸ quartic
  rw [countUnion] at count
  have twoL : left.card = 2 := by omega
  have apart : Disjoint left right := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  have intoQ : left ∪ right ⊆ q.toFinset := union.symm.subset
  have intoShort : left ⊆ (project pins q).toFinset := by
    intro l hl
    apply List.mem_toFinset.mpr
    exact mem_project.mpr ⟨List.mem_toFinset.mp (intoQ (Finset.mem_union_left _ hl)),
      free l (List.mem_filter.mp (List.mem_toFinset.mp hl)).1⟩
  have bound := (List.toFinset_card_le (project pins q)).trans short
  have same := Finset.eq_of_subset_of_card_le intoShort (bound.trans_eq twoL.symm)
  have noRightPin : ∀ l ∈ pins, l ∉ s := by
    intro l hpin inS
    by_cases eq : l = t
    · subst l
      exact free p hp (matched.symm ▸ List.mem_map_of_mem hpin)
    · have body : l ∈ right := List.mem_toFinset.mpr (List.mem_filter.mpr ⟨inS,bne_iff_ne.mpr eq⟩)
      have inQ := List.mem_toFinset.mp (intoQ (Finset.mem_union_right _ body))
      exact pin_misses_false agrees badQuartic l hpin inQ
  apply force_unit hs ht (wide s hs) (show right.card = 2 by omega) (matched ▸ free p hp) _ noRightPin
  intro l hl
  by_contra away
  have inR : l ∈ right := List.mem_toFinset.mpr hl
  have onQ := List.mem_toFinset.mp (intoQ (Finset.mem_union_right _ inR))
  have inShort := List.mem_toFinset.mpr (mem_project.mpr ⟨onQ,away⟩)
  exact Finset.disjoint_left.mp apart (same.symm ▸ inShort) inR

attribute [local irreducible] quartic in
private theorem quartic_survives {f : CNF Nat} {pins q : Clause Nat} {a : Nat → Bool}
    (wide : ∀ r ∈ f, r.length ≤ 3) (hq : q ∈ quartic f) (short : (project pins q).length ≤ 2)
    (agrees : ∀ l ∈ pins, a l.1 = l.2) (model : (HornHull.binaryPart (f.restrictList pins)).eval a = true)
    (settled : (f.restrictList pins).findUnit? = none) : q.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro bad
  obtain ⟨card4,r,hr,s,hs,p,hp,ht,union⟩ := quartic_parents wide hq
  have matched : p.1 = (opposite p).1 := rfl
  have noUnit (t : Lit) : [t] ∉ f.restrictList pins := fun h =>
    (CNF.findUnit?_eq_none_iff.mp settled) [t] h (by simp)
  cases left : r.eval a
  · exact noUnit _ (sibling_unit hr hs hp ht matched wide card4 union short left bad agrees model)
  · cases right : s.eval a
    · rw [Finset.union_comm] at union
      exact noUnit _ (sibling_unit hs hr ht hp matched.symm wide card4 union short right bad agrees model)
    · have merged := BoundedInputResolution.join_sound r s p a left right
      obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp merged
      have kept : l ∈ q := by
        apply List.mem_toFinset.mp
        rw [union,← join_toFinset]
        exact List.mem_toFinset.mpr hl
      exact (ne_flip l.2) (on.symm.trans ((Clause.eval_eq_false_iff ..).mp bad l kept))

private theorem retained_source {g : CNF Nat} {pins d : Clause Nat}
    (distinct : (pins.map Prod.fst).Nodup) (live : d ∈ g.restrictList pins) :
    ∃ r ∈ g, d = project pins r ∧ ∀ l ∈ pins, l ∉ r := by
  induction pins generalizing g with
  | nil => exact ⟨d,live,by simp [project]⟩
  | cons p ps ih =>
    obtain ⟨mid,hm,equal,miss⟩ := ih (List.nodup_cons.mp distinct).2 live
    obtain ⟨r,hr,off,rfl⟩ := CNF.mem_restrict.mp hm
    have fromSingle : r.filter (· ≠ (p.1,!p.2)) ∈ CNF.restrictList ([r] : CNF Nat) [p] :=
      CNF.mem_restrict.mpr ⟨r,List.mem_singleton_self _,off,rfl⟩
    obtain ⟨q,hq,translated⟩ := project_of_survives fromSingle
    have same := List.mem_singleton.mp hq
    subst q
    refine ⟨r,hr,equal.trans (translated ▸ (project_append [p] ps r).symm),?_⟩
    intro l hl inR
    rcases List.mem_cons.mp hl with rfl | tail
    · exact off inR
    · have apart : l.1 ≠ p.1 := fun e =>
        (List.nodup_cons.mp distinct).1 (e ▸ List.mem_map_of_mem tail)
      apply miss l tail
      apply List.mem_filter.mpr
      refine ⟨inR,decide_eq_true ?_⟩
      intro e
      have sameName : l.1 = ((p.1,!p.2) : Lit).1 := congrArg Prod.fst e
      exact apart sameName

private theorem assignment_outside (pins : Clause Nat) (a : Nat → Bool) {v : Nat}
    (away : v ∉ pins.map Prod.fst) : CNF.applyAssignList pins a v = a v := by
  induction pins with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at away
    obtain ⟨head,tail⟩ := away
    rw [CNF.applyAssignList_cons,Function.update_of_ne head,ih tail]

private theorem project_true {a : Nat → Bool} {pins r : Clause Nat}
    (agrees : ∀ l ∈ pins, a l.1 = l.2) (miss : ∀ l ∈ pins, l ∉ r) (yes : r.eval a = true) :
    (project pins r).eval a = true := by
  obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp yes
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,mem_project.mpr ⟨hl,?_⟩,on⟩
  intro assigned
  obtain ⟨t,ht,equal⟩ := List.mem_map.mp assigned
  have same : t = l := Prod.ext equal ((agrees t ht).symm.trans (equal ▸ on))
  exact miss t ht (same.symm ▸ hl)

private theorem eval_short_source {f : CNF Nat} {pins r : Clause Nat} {a : Nat → Bool}
    (used : r ∈ f) (short : (project pins r).length ≤ 2)
    (agrees : ∀ l ∈ pins, a l.1 = l.2)
    (model : (HornHull.binaryPart (f.restrictList pins)).eval a = true) : r.eval a = true := by
  apply Bool.eq_true_of_not_eq_false
  intro bad
  have found : project pins r ∈ HornHull.binaryPart (f.restrictList pins) :=
    List.mem_filter.mpr ⟨project_present used (pin_misses_false agrees bad),decide_eq_true short⟩
  exact Bool.false_ne_true ((project_false bad).symm.trans ((CNF.eval_eq_true_iff ..).mp model _ found))

def unitBoard (f : CNF Nat) (e : Pair) : CNF Nat :=
  HornHull.binaryPart (f.restrictList (denial e)).unitPropagate

def unitRejects (f : CNF Nat) (e : Pair) : Bool := !TwoSAT.solve (unitBoard f e)

private theorem rejection_exact (g : CNF Nat) :
    (!TwoSAT.solve (HornHull.binaryPart g)) = true ↔ ¬ (HornHull.binaryPart g).Satisfiable := by
  have answer := (TwoSAT.solve_eq_true_iff _).trans (and_iff_right (Obstruction.binary_width g))
  cases h : TwoSAT.solve (HornHull.binaryPart g) <;> simp [answer.symm,h]

theorem unitRejects_iff (f : CNF Nat) (e : Pair) :
    unitRejects f e = true ↔ ¬ (unitBoard f e).Satisfiable :=
  rejection_exact _

theorem unitRejects_entails {f : CNF Nat} {e : Pair} (bad : unitRejects f e = true)
    {a : Nat → Bool} (model : f.eval a = true) : Clause.eval a [e.1,e.2] = true := by
  apply Bool.eq_true_of_not_eq_false
  intro denialFalse
  have agrees : CNF.applyAssignList (denial e) a = a := by
    have first := (Clause.eval_eq_false_iff ..).mp denialFalse e.1 (by simp)
    have second := (Clause.eval_eq_false_iff ..).mp denialFalse e.2 (by simp)
    change Function.update (Function.update a e.2.1 (!e.2.2)) e.1.1 (!e.1.2) = a
    rw [← second,Function.update_eq_self,← first,Function.update_eq_self]
  have restricted : (f.restrictList (denial e)).eval a = true :=
    (CNF.eval_restrictList ..).trans (agrees.symm ▸ model)
  have propagated := ((CNF.eval_unitPropagate_iff _ a).mpr restricted).2
  exact (unitRejects_iff _ _).mp bad ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp propagated r (List.mem_filter.mp hr).1⟩

attribute [local irreducible] buffer quartic HornHull.binaryPart CNF.unitPropagate in
theorem unitRestriction_simulates {f : CNF Nat} {ps : Clause Nat}
    (wide : ∀ r ∈ f, r.length ≤ 3) (distinct : (ps.map Prod.fst).Nodup)
    (possible : (HornHull.binaryPart (f.restrictList ps).unitPropagate).Satisfiable) :
    (HornHull.binaryPart ((buffer f).restrictList ps)).Satisfiable := by
  obtain ⟨a,model⟩ := possible
  let h := f.restrictList ps
  let trail := h.unitTrail
  let all := ps ++ trail
  let ext := CNF.applyAssignList all a
  have disjoint : List.Disjoint (ps.map Prod.fst) (trail.map Prod.fst) := by
    intro v hp ht
    obtain ⟨l,hl,same⟩ := List.mem_map.mp ht
    have seen : v ∈ h.vars := same ▸ CNF.mem_vars_of_mem_unitTrail h hl
    have fresh := (Finset.mem_sdiff.mp ((CNF.vars_restrictList_subset f ps) (List.mem_toFinset.mpr seen))).2
    exact fresh (List.mem_toFinset.mpr hp)
  have allDistinct : (all.map Prod.fst).Nodup := by
    rw [List.map_append,List.nodup_append]
    exact ⟨distinct,CNF.unitTrail_nodup_vars h,fun x hx _ hy same => disjoint hx (same.symm ▸ hy)⟩
  have agrees (l : Lit) (hl : l ∈ all) : ext l.1 = l.2 := CNF.applyAssignList_eq_of_nodup allDistinct a hl
  have endEq : f.restrictList all = h.unitPropagate := by
    unfold all h
    rw [CNF.unitPropagate_eq_restrictList]
    exact List.foldl_append
  have smallModel : (HornHull.binaryPart (f.restrictList all)).eval ext = true := by
    have base : (HornHull.binaryPart (f.restrictList all)).eval a = true := by
      rw [endEq]
      exact model
    refine (CNF.eval_congr fun v used => ?_).trans base
    obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
    rw [HornHull.binaryPart] at hr
    have live : v ∈ (f.restrictList all).vars := CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,hl⟩
    have fresh := (Finset.mem_sdiff.mp (CNF.vars_restrictList_subset f all (List.mem_toFinset.mpr live))).2
    exact assignment_outside all a (fun on => fresh (List.mem_toFinset.mpr on))
  have settled : (f.restrictList all).findUnit? = none := endEq.symm ▸ CNF.findUnit?_unitPropagate h
  refine ⟨ext,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro d used
  have small := Obstruction.binary_width _ _ used
  rw [HornHull.binaryPart] at used
  obtain ⟨r,hr,equal,miss⟩ := retained_source distinct (List.mem_filter.mp used).1
  have short : (project all r).length ≤ 2 := by
    rw [project_append,← equal]
    exact (List.length_filter_le ..).trans small
  have hit : r.eval ext = true := by
    rw [buffer] at hr
    rcases List.mem_append.mp hr with original | widened
    · exact eval_short_source original short agrees smallModel
    · exact quartic_survives wide widened short agrees smallModel settled
  rw [equal]
  exact project_true (fun l hl => agrees l (List.mem_append_left _ hl)) miss hit

theorem unitBoard_simulates {f : CNF Nat} {e : Pair}
    (wide : ∀ r ∈ f, r.length ≤ 3) (apart : e.1.1 ≠ e.2.1)
    (possible : (unitBoard f e).Satisfiable) : (board (buffer f) e).Satisfiable :=
  unitRestriction_simulates (ps := denial e) wide
    (by simpa [denial,LiteralSelector.NAEMotif.neg] using apart) possible

attribute [local irreducible] unitRejects rejects in
theorem unitRejects_dominates {f : CNF Nat} {e : Pair} (wide : ∀ r ∈ f, r.length ≤ 3)
    (apart : e.1.1 ≠ e.2.1) (old : rejects (buffer f) e = true) : unitRejects f e = true := by
  apply (unitRejects_iff _ _).mpr
  intro possible
  exact (rejects_iff _ _).mp old (unitBoard_simulates wide apart possible)

end CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation
