import ResidualFourCubeMask
import BinaryCoreSummary
import BinaryCoreBarrier

/-! Test majority closure of four cubes without enumerating assignments to their names. -/
namespace CanonicalResidual.FourCube

open Cslib.Logic.PL
open BoundaryStates (Fits MajorityClosed majority)

abbrev Term := Clause Nat
abbrev Quad := Term × Term × Term × Term
abbrev Triple := Term × Term × Term

def terms (q : Quad) : CNF Nat := [q.1,q.2.1,q.2.2.1,q.2.2.2]

def names (q : Quad) : List Nat := (terms q).distinctVars

def Models (q : Quad) (a : Nat → Bool) : Prop := ∃ t ∈ terms q, Fits a t

def rejects (t : Term) (v : Nat) (b : Bool) : Bool := t.contains (v,!b)

def mask (q : Quad) (v : Nat) (b : Bool) : Mask :=
  (rejects q.1 v b,rejects q.2.1 v b,rejects q.2.2.1 v b,rejects q.2.2.2 v b)

def allowed (t : Triple) (v : Nat) (b : Bool) : Bool :=
  [false,true].any fun x => [false,true].any fun y => [false,true].any fun z =>
    !rejects t.1 v x && !rejects t.2.1 v y && !rejects t.2.2 v z && (majority x y z == b)

theorem allowed_exact (t : Triple) (v : Nat) (b : Bool) :
    allowed t v b = true ↔ ∃ x y z : Bool, rejects t.1 v x = false ∧ rejects t.2.1 v y = false ∧
      rejects t.2.2 v z = false ∧ majority x y z = b := by
  have all (b : Bool) : b ∈ [false,true] := by cases b <;> decide
  simp only [allowed,List.any_eq_true,all,true_and,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,and_assoc]

def allowedColumn (q : Quad) (accept : Nat → Bool → Bool) (v : Nat) : List Mask :=
  ([false,true].filter (accept v)).map (mask q v)

def column (q : Quad) (t : Triple) (v : Nat) : List Mask := allowedColumn q (allowed t) v

private theorem mem_allowedColumn {q : Quad} {accept : Nat → Bool → Bool} {v : Nat} {s : Mask} :
    s ∈ allowedColumn q accept v ↔ ∃ b, accept v b = true ∧ mask q v b = s := by
  have all (b : Bool) : b ∈ [false,true] := by cases b <;> decide
  simp only [allowedColumn,List.mem_map,List.mem_filter,all,true_and]

def signatures (q : Quad) (a : Nat → Bool) : List Nat → Mask
  | [] => zero
  | v::rest => join (mask q v (a v)) (signatures q a rest)

private theorem join_zero (s : Mask) : join s zero = s := by
  rcases s with ⟨a,b,c,d⟩
  simp [join,zero]

theorem zero_join (s : Mask) : join zero s = s := by
  rcases s with ⟨a,b,c,d⟩
  simp [join,zero]

private theorem join_assoc (s t u : Mask) : join (join s t) u = join s (join t u) := by
  simp [join,Bool.or_assoc]

private theorem signatures_agree {q : Quad} {a b : Nat → Bool} {vs : List Nat}
    (same : ∀ v ∈ vs, a v = b v) : signatures q a vs = signatures q b vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    rw [signatures,signatures,same v List.mem_cons_self,ih (fun w hw => same w (List.mem_cons_of_mem _ hw))]

theorem walk_assign (q : Quad) (accept : Nat → Bool → Bool) {vs : List Nat} (nd : vs.Nodup) (s out : Mask) :
    Walk (vs.map (allowedColumn q accept)) s out ↔ ∃ a : Nat → Bool,
      (∀ v ∈ vs, accept v (a v) = true) ∧ out = join s (signatures q a vs) := by
  induction vs generalizing s with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨fun _ => false,by simp,by simp [signatures,join_zero]⟩
    · rintro ⟨a,_,eq⟩
      simp only [signatures,join_zero] at eq
      subst out
      exact .nil _
  | cons v vs ih =>
    have fresh := (List.nodup_cons.mp nd).1
    have unique := (List.nodup_cons.mp nd).2
    constructor
    · intro walk
      cases walk with
      | cons present tail =>
        obtain ⟨b,yes,rfl⟩ := mem_allowedColumn.mp present
        obtain ⟨a,keep,result⟩ := (ih unique _).mp tail
        let chosen := Function.update a v b
        have later (w : Nat) (hw : w ∈ vs) : chosen w = a w := by
          have different : w ≠ v := fun eq => fresh (eq ▸ hw)
          exact Function.update_of_ne different _ _
        have now : chosen v = b := Function.update_self ..
        refine ⟨chosen,fun w hw => ?_,?_⟩
        · rcases List.mem_cons.mp hw with rfl | tail
          · rwa [now]
          · rw [later w tail]
            exact keep w tail
        · rw [signatures,now,signatures_agree later,← join_assoc]
          exact result
    · rintro ⟨a,ok,result⟩
      have selected : mask q v (a v) ∈ allowedColumn q accept v := mem_allowedColumn.mpr ⟨a v,ok v List.mem_cons_self,rfl⟩
      apply Walk.cons selected
      apply (ih unique _).mpr
      refine ⟨a,fun w hw => ok w (List.mem_cons_of_mem _ hw),?_⟩
      simpa only [signatures,join_assoc] using result

theorem name_mem {q : Quad} {t : Term} (used : t ∈ terms q) {l : Literal Nat} (there : l ∈ t) : l.1 ∈ names q :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨t,used,l.2,there⟩)

theorem failure_exact (q : Quad) (a : Nat → Bool) :
    signatures q a (names q) = full ↔ ¬ Models q a := by
  have components (vs : List Nat) : signatures q a vs =
      (vs.any (fun v => rejects q.1 v (a v)),vs.any (fun v => rejects q.2.1 v (a v)),
       vs.any (fun v => rejects q.2.2.1 v (a v)),vs.any (fun v => rejects q.2.2.2 v (a v))) := by
    induction vs with
    | nil => rfl
    | cons v rest ih => simp only [signatures,ih,join,mask,List.any_cons]
  have flag (t : Term) (ht : t ∈ terms q) :
      (names q).any (fun v => rejects t v (a v)) = true ↔ ¬ Fits a t := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨v,_,off⟩ fit
      have hit : (v,!a v) ∈ t := List.contains_iff_mem.mp off
      have no : a v = !a v := fit (v,!a v) hit
      cases h : a v <;> simp [h] at no
    · intro no
      apply Classical.byContradiction
      intro none
      apply no
      intro l hl
      by_cases good : a l.1 = l.2
      · exact good
      · have bit : l.2 = !a l.1 := Bool.eq_not_of_ne (Ne.symm good)
        have eq : (l.1,!a l.1) = l := Prod.ext rfl bit.symm
        exact (none ⟨l.1,name_mem ht hl,List.contains_iff_mem.mpr (eq.symm ▸ hl)⟩).elim
  rw [components]
  have h₁ := flag q.1 (by simp [terms])
  have h₂ := flag q.2.1 (by simp [terms])
  have h₃ := flag q.2.2.1 (by simp [terms])
  have h₄ := flag q.2.2.2 (by simp [terms])
  simp only [full,Prod.mk.injEq,h₁,h₂,h₃,h₄]
  constructor
  · rintro ⟨f₁,f₂,f₃,f₄⟩ ⟨t,used,fit⟩
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl
    · exact f₁ fit
    · exact f₂ fit
    · exact f₃ fit
    · exact f₄ fit
  · intro no
    exact ⟨fun h => no ⟨_,by simp [terms],h⟩,fun h => no ⟨_,by simp [terms],h⟩,
      fun h => no ⟨_,by simp [terms],h⟩,fun h => no ⟨_,by simp [terms],h⟩⟩

def hole (q : Quad) (t : Triple) : Bool := (run ((names q).map (column q t))).contains full

theorem hole_exact (q : Quad) (t : Triple) : hole q t = true ↔ ∃ a : Nat → Bool,
    (∀ v ∈ names q, allowed t v (a v) = true) ∧ ¬ Models q a := by
  have nd : (names q).Nodup := CNF.nodup_distinctVars (terms q)
  rw [hole,List.contains_iff_mem,run_exact]
  change Walk ((names q).map (allowedColumn q (allowed t))) zero full ↔ _
  rw [walk_assign q (allowed t) nd]
  simp only [zero_join,eq_comm (a := full),failure_exact]

private theorem rejects_false {t : Term} {v : Nat} {b : Bool} (none : rejects t v b = false)
    {l : Literal Nat} (used : l ∈ t) (name : l.1 = v) : b = l.2 := by
  by_cases yes : b = l.2
  · exact yes
  · have opposite : l.2 = !b := Bool.eq_not_of_ne (Ne.symm yes)
    have eq : (v,!b) = l := Prod.ext name.symm opposite.symm
    exact (Bool.false_ne_true (none.symm.trans (List.contains_iff_mem.mpr (eq.symm ▸ used)))).elim

private theorem fits_compatible {t : Term} {a : Nat → Bool} (fit : Fits a t) (v : Nat) :
    rejects t v (a v) = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have wrong : a v = !a v := fit (v,!a v) (List.contains_iff_mem.mp hit)
  cases h : a v <;> simp [h] at wrong

private theorem realizes_median {q : Quad} {t : Triple} {a : Nat → Bool}
    (x : t.1 ∈ terms q) (y : t.2.1 ∈ terms q) (z : t.2.2 ∈ terms q)
    (live : ∀ v ∈ names q, allowed t v (a v) = true) :
    ∃ x y z : Nat → Bool, Fits x t.1 ∧ Fits y t.2.1 ∧ Fits z t.2.2 ∧
      ∀ v ∈ names q, majority (x v) (y v) (z v) = a v := by
  classical
  have point (v : Nat) : ∃ u w j : Bool, v ∈ names q →
      rejects t.1 v u = false ∧ rejects t.2.1 v w = false ∧ rejects t.2.2 v j = false ∧
      majority u w j = a v := by
    by_cases h : v ∈ names q
    · obtain ⟨u,w,j,legal⟩ := (allowed_exact t v (a v)).mp (live v h)
      exact ⟨u,w,j,fun _ => legal⟩
    · exact ⟨false,false,false,fun yes => (h yes).elim⟩
  choose u w j h using point
  refine ⟨u,w,j,?_,?_,?_,fun v hv => (h v hv).2.2.2⟩
  · intro l hl
    exact rejects_false (h l.1 (name_mem x hl)).1 hl rfl
  · intro l hl
    exact rejects_false (h l.1 (name_mem y hl)).2.1 hl rfl
  · intro l hl
    exact rejects_false (h l.1 (name_mem z hl)).2.2.1 hl rfl

def closedCheck (q : Quad) : Bool := (terms q).all fun x => (terms q).all fun y =>
  (terms q).all fun z => !hole q (x,y,z)

theorem closedCheck_exact (q : Quad) : closedCheck q = true ↔ MajorityClosed (Models q) := by
  simp only [closedCheck,List.all_eq_true,Bool.not_eq_true']
  constructor
  · intro none x y z mx my mz
    obtain ⟨p,hp,yesP⟩ := mx
    obtain ⟨r,hr,yesR⟩ := my
    obtain ⟨s,hs,yesS⟩ := mz
    by_contra no
    have found : hole q (p,r,s) = true := (hole_exact ..).mpr
      ⟨_,fun v _ => (allowed_exact ..).mpr ⟨x v,y v,z v,
        fits_compatible yesP v,fits_compatible yesR v,fits_compatible yesS v,rfl⟩,no⟩
    exact Bool.false_ne_true ((none p hp r hr s hs).symm.trans found)
  · intro closed p hp r hr s hs
    apply Bool.eq_false_iff.mpr
    intro found
    obtain ⟨a,okay,no⟩ := (hole_exact ..).mp found
    obtain ⟨x,y,z,mx,my,mz,agrees⟩ := realizes_median hp hr hs okay
    obtain ⟨t,ht,fit⟩ := closed x y z ⟨p,hp,mx⟩ ⟨r,hr,my⟩ ⟨s,hs,mz⟩
    exact no ⟨t,ht,fun l hl => (agrees l.1 (name_mem ht hl)).symm.trans (fit l hl)⟩

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def conflict (t : Term) : Bool := t.any fun l => t.contains (flip l)

theorem conflict_exact (t : Term) : conflict t = true ↔ ¬ ∃ a : Nat → Bool, Fits a t := by
  simp only [conflict,List.any_eq_true,List.contains_iff_mem]
  constructor
  · rintro ⟨l,yes,opposite⟩ ⟨a,fit⟩
    have u := fit l yes
    have v := fit (flip l) opposite
    change a l.1 = !l.2 at v
    have incompatible := u.symm.trans v
    cases h : l.2 <;> simp [h] at incompatible
  · intro no
    by_contra unmarked
    apply no
    refine ⟨fun v => t.contains (v,true),?_⟩
    rintro ⟨v,b⟩ seen
    cases b
    · apply Bool.eq_false_iff.mpr
      intro opposite
      exact unmarked ⟨(v,false),seen,List.contains_iff_mem.mp opposite⟩
    · exact List.contains_iff_mem.mpr seen

theorem denial_exact (r : Clause Nat) (a : Nat → Bool) : r.eval a = false ↔ Fits a (r.map flip) := by
  simp only [Clause.eval,List.any_eq_false,Fits,List.forall_mem_map,Literal.eval,flip]
  refine forall_congr' (fun l => imp_congr_right (fun _ => ?_))
  cases a l.1 <;> cases l.2 <;> decide

def entails (t : Term) (r : Clause Nat) : Bool := conflict (t++r.map flip)

theorem entails_exact (t : Term) (r : Clause Nat) : entails t r = true ↔
    ∀ a : Nat → Bool, Fits a t → r.eval a = true := by
  rw [entails,conflict_exact]
  have coupled (a : Nat → Bool) : Fits a (t++r.map flip) ↔ Fits a t ∧ r.eval a = false := by
    rw [denial_exact]
    simp only [Fits,List.forall_mem_append]
  simp only [coupled]
  constructor
  · intro no a fit
    cases state : r.eval a
    · exact (no ⟨a,fit,state⟩).elim
    · rfl
  · rintro all ⟨a,fit,off⟩
    exact Bool.false_ne_true (off.symm.trans (all a fit))

def summary (q : Quad) : CNF Nat := (BinaryCoreSummary.catalog (names q)).filter fun r =>
  (terms q).all fun t => entails t r

theorem summary_width (q : Quad) : ∀ r ∈ summary q, r.length ≤ 2 := fun _r hr =>
  ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp hr).1).1

theorem summary_length (q : Quad) : (summary q).length ≤ 1+2*(names q).length+4*(names q).length^2 := by
  rw [← BinaryCoreSummary.catalog_length]
  exact List.length_filter_le _ _

theorem summary_sound (q : Quad) (a : Nat → Bool) (model : Models q a) : (summary q).eval a = true := by
  obtain ⟨t,ht,fit⟩ := model
  exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => (entails_exact _ _).mp
    (List.all_eq_true.mp (List.mem_filter.mp hr).2 t ht) a fit)

theorem summary_exact {q : Quad} (closed : MajorityClosed (Models q)) (a : Nat → Bool) :
    (summary q).eval a = true ↔ Models q a := by
  refine ⟨fun yes => ?_,summary_sound q a⟩
  let target := (names q).map fun v => (v,a v)
  have binds (l : Literal Nat) (used : l ∈ target) : l.1 ∈ names q ∧ a l.1 = l.2 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨hv,rfl⟩
  have every : BoundaryStates.PairTests (Models q) target := by
    intro test width inside
    by_contra none
    let deny : Clause Nat := test.map flip
    have inCatalog : deny ∈ BinaryCoreSummary.catalog (names q) := by
      apply (BinaryCoreSummary.catalog_spec _ _).mpr
      refine ⟨by simpa [deny] using width,?_⟩
      intro l hl
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hl
      exact (binds b (inside b hb)).1
    have twice (x : Nat → Bool) : deny.eval x = false ↔ Fits x test := by
      rw [denial_exact]
      have invol : (test.map flip).map flip = test := by
        simp only [List.map_map,Function.comp_def,flip,Bool.not_not,Prod.mk.eta]
        change test.map id = test
        simp
      rw [invol]
    have accepted : deny ∈ summary q := List.mem_filter.mpr ⟨inCatalog,List.all_eq_true.mpr fun t ht =>
      (entails_exact _ _).mpr fun b hb => by
        cases h : deny.eval b
        · exact (none ⟨b,⟨t,ht,hb⟩,(twice b).mp h⟩).elim
        · rfl⟩
    have wrong := (twice a).mpr (fun l hl => (binds l (inside l hl)).2)
    exact Bool.false_ne_true (wrong.symm.trans ((CNF.eval_eq_true_iff ..).mp yes deny accepted))
  obtain ⟨b,⟨t,ht,model⟩,fits⟩ := BoundaryStates.extendFromPairTests (Models q) closed target every
  refine ⟨t,ht,fun l hl => ?_⟩
  exact (fits (l.1,a l.1) (List.mem_map_of_mem (name_mem ht hl))).symm.trans (model l hl)

def synth (q : Quad) : Option (CNF Nat) := if closedCheck q then some (summary q) else none

theorem synth_exact {q : Quad} {g : CNF Nat} (hit : synth q = some g) :
    (∀ r ∈ g, r.length ≤ 2) ∧ ∀ a, g.eval a = true ↔ Models q a := by
  unfold synth at hit
  split at hit
  · rename_i okay
    cases Option.some.inj hit
    exact ⟨summary_width q,summary_exact ((closedCheck_exact q).mp okay)⟩
  · contradiction

theorem decline_no_binary {q : Quad} (no : synth q = none) (g : CNF Nat) (width : ∀ r ∈ g, r.length ≤ 2) :
    ¬ ∀ a, GuardedCoreProjection.Projects g (names q) a ↔ Models q a := by
  intro representation
  have closed : MajorityClosed (Models q) := fun a b c ha hb hc =>
    (representation _).mp (BinaryCoreSummary.projected_majority g (names q) width a b c
      ((representation a).mpr ha) ((representation b).mpr hb) ((representation c).mpr hc))
  simp [synth,(closedCheck_exact q).mpr closed] at no

end CanonicalResidual.FourCube
