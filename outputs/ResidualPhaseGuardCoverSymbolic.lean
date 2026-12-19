import ResidualPhaseGuardCoverMinimum
import ResidualPhasePrimeBasisScan

/-! Compute the demands of a finite phase cut from two source formulas without
enumerating the assignments of the cut. -/
namespace CanonicalResidual.ProjectionWidth.GuardCover.Symbolic

open Cslib.Logic.PL
open PrimeBasis (Aligned crossing in_crossing pack pack_member pack_holds)
open WideAuxiliary.JointBoundary.GuardTable (Guard active rowGuard mem_rowGuard forget)

abbrev Cut := List Nat

def inside (cut : Cut) (c : Clause Nat) : Clause Nat :=
  c.filter fun l => cut.contains l.1

def outside (cut : Cut) (c : Clause Nat) : Clause Nat :=
  c.filter fun l => !cut.contains l.1

def cofactor (cut : Cut) (f : CNF Nat) (a : Nat → Bool) : CNF Nat :=
  (f.filter fun c => !(inside cut c).eval a).map (outside cut)

def faces (cut : Cut) (p : Unate.Phases) (b : Context cut.toFinset) : Key :=
  let a := paste b (fun _ => false)
  crossing (pack (cofactor cut p.1 a)) (pack (cofactor cut p.2 a))

def selected (cut : Cut) (r : Clause Nat) (f : CNF Nat) : CNF Nat :=
  (f.filter fun c => (outside cut c).all r.contains).map (inside cut)

theorem clause_false_iff {f : CNF Nat} {a : Nat → Bool} :
    f.eval a = false ↔ ∃ c ∈ f, c.eval a = false := by
  constructor
  · intro no
    by_contra! yes
    have good : f.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun c h =>
      Bool.eq_true_of_not_eq_false (yes c h)
    rw [no] at good
    contradiction
  · rintro ⟨c,hc,bad⟩
    cases hf : f.eval a with
    | false => rfl
    | true => have good := (CNF.eval_eq_true_iff ..).mp hf c hc
              rw [bad] at good
              contradiction

private theorem row_eval_agree {c : Clause Nat} {a a' : Nat → Bool}
    (agree : ∀ l ∈ c, a l.1 = a' l.1) : c.eval a = c.eval a' := by
  rw [Bool.eq_iff_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  exact ⟨fun ⟨l,hl,h⟩ => ⟨l,hl,(agree l hl).symm.trans h⟩,
    fun ⟨l,hl,h⟩ => ⟨l,hl,(agree l hl).trans h⟩⟩

theorem inside_eval (cut : Cut) (a : Nat → Bool) (c : Clause Nat) :
    (inside cut c).eval (paste (phaseOf cut.toFinset a) (fun _ => false)) = (inside cut c).eval a := by
  apply row_eval_agree
  intro l hl
  have h : l.1 ∈ cut.toFinset := by
    simpa [List.mem_toFinset,List.contains_iff_mem] using (List.mem_filter.mp hl).2
  simp [paste,h,phaseOf]

private theorem row_split (cut : Cut) (a : Nat → Bool) (c : Clause Nat) :
    c.eval a = ((inside cut c).eval a || (outside cut c).eval a) := by
  rw [Bool.eq_iff_iff,Bool.or_eq_true,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff,Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l,hl,v⟩
    cases d : cut.contains l.1
    · exact Or.inr ⟨l,List.mem_filter.mpr ⟨hl,by rw [d]; rfl⟩,v⟩
    · exact Or.inl ⟨l,List.mem_filter.mpr ⟨hl,d⟩,v⟩
  · rintro (⟨l,hl,v⟩ | ⟨l,hl,v⟩)
    · exact ⟨l,(List.mem_filter.mp hl).1,v⟩
    · exact ⟨l,(List.mem_filter.mp hl).1,v⟩

theorem cofactor_exact (cut : Cut) (f : CNF Nat) (a : Nat → Bool) :
    (cofactor cut f (paste (phaseOf cut.toFinset a) (fun _ => false))).eval a = true ↔
      f.eval a = true := by
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [cofactor,List.forall_mem_map,List.mem_filter,Bool.not_eq_true',inside_eval]
  constructor
  · intro good c hc
    rw [row_split cut a c,Bool.or_eq_true]
    cases hit : (inside cut c).eval a
    · exact Or.inr (good c ⟨hc,hit⟩)
    · exact Or.inl rfl
  · rintro good c ⟨hc,bad⟩
    simpa only [row_split cut a c,bad,Bool.false_or] using good c hc

theorem faces_exact (cut : Cut) (p : Unate.Phases) (a : Nat → Bool) :
    Model (faces cut p) a ↔ Unate.model p a := by
  rw [Model,faces,PrimeBasis.crossing_holds,pack_holds,pack_holds,cofactor_exact,cofactor_exact,Unate.model]

def Coherent (cut : Cut) (p : Unate.Phases) (sign : Nat → Bool) : Prop :=
  ∀ l ∈ PrimeBasis.vocabulary p, l.1 ∉ cut → l.2 = sign l.1

theorem faces_stable {cut : Cut} {p : Unate.Phases} {sign : Nat → Bool}
    (coherent : Coherent cut p sign) : Stable (faces cut p) sign := by
  intro b
  have fromRow (f : CNF Nat) {x : Row}
      (hx : x ∈ pack (cofactor cut f (paste b (fun _ => false)))) {l : Literal Nat} (hl : l ∈ x) :
      l ∈ f.flatten ∧ l.1 ∉ cut := by
    obtain ⟨pure,hp,rfl⟩ := pack_member.mp hx
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hp
    have h := List.mem_filter.mp (List.mem_toFinset.mp hl)
    exact ⟨List.mem_flatten.mpr ⟨old,(List.mem_filter.mp ho).1,h.1⟩,by
      simpa [List.contains_iff_mem] using h.2⟩
  have carried (r : Row) (hr : r ∈ faces cut p b) (l : Literal Nat) (hl : l ∈ r) :
      l ∈ PrimeBasis.vocabulary p ∧ l.1 ∉ cut := by
    obtain ⟨u,hu,v,hv,rfl⟩ := in_crossing.mp hr
    rcases Finset.mem_union.mp hl with h | h
    · obtain ⟨listed,away⟩ := fromRow p.1 hu h
      exact ⟨List.mem_dedup.mpr (List.mem_append_left _ listed),away⟩
    · obtain ⟨listed,away⟩ := fromRow p.2 hv h
      exact ⟨List.mem_dedup.mpr (List.mem_append_right _ listed),away⟩
  exact ⟨fun r hr l hl => coherent _ (carried r hr l hl).1 (carried r hr l hl).2,
    fun r hr l hl yes => (carried r hr l hl).2 (List.mem_toFinset.mp yes)⟩

private theorem selected_member {cut : Cut} {r : Clause Nat} {f : CNF Nat} {c : Clause Nat} :
    c ∈ selected cut r f ↔ ∃ src ∈ f, (outside cut src).toFinset ⊆ r.toFinset ∧ inside cut src = c := by
  simp only [selected,List.mem_map,List.mem_filter,List.all_eq_true,List.contains_iff_mem,and_assoc]
  simp only [Finset.subset_iff,List.mem_toFinset]

private theorem selected_failed (cut : Cut) (r : Clause Nat) (f : CNF Nat) (a : Nat → Bool) :
    (selected cut r f).eval a = false ↔
      ∃ s ∈ pack (cofactor cut f (paste (phaseOf cut.toFinset a) (fun _ => false))), s ⊆ r.toFinset := by
  rw [clause_false_iff]
  constructor
  · rintro ⟨c,hc,bad⟩
    obtain ⟨src,hs,sub,rfl⟩ := selected_member.mp hc
    exact ⟨(outside cut src).toFinset,pack_member.mpr ⟨outside cut src,
      List.mem_map_of_mem (List.mem_filter.mpr ⟨hs,by simp [inside_eval,bad]⟩),rfl⟩,sub⟩
  · rintro ⟨s,hs,sub⟩
    obtain ⟨c,hc,rfl⟩ := pack_member.mp hs
    obtain ⟨src,hsrc,rfl⟩ := List.mem_map.mp hc
    have bad := (List.mem_filter.mp hsrc).2
    refine ⟨inside cut src,selected_member.mpr ⟨src,(List.mem_filter.mp hsrc).1,sub,rfl⟩,?_⟩
    simpa [inside_eval] using bad

theorem blocked_iff (cut : Cut) (p : Unate.Phases) (r : Clause Nat) (a : Nat → Bool) :
    ((selected cut r p.1).eval a = false ∧ (selected cut r p.2).eval a = false) ↔
      ∃ s ∈ faces cut p (phaseOf cut.toFinset a), s ⊆ r.toFinset := by
  rw [selected_failed,selected_failed]
  constructor
  · rintro ⟨⟨u,hu,subU⟩,⟨v,hv,subV⟩⟩
    exact ⟨u ∪ v,in_crossing.mpr ⟨u,hu,v,hv,rfl⟩,Finset.union_subset subU subV⟩
  · rintro ⟨s,hs,sub⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := in_crossing.mp hs
    exact ⟨⟨u,hu,(Finset.subset_union_left).trans sub⟩,⟨v,hv,(Finset.subset_union_right).trans sub⟩⟩

def removeLiteral (r : Clause Nat) (l : Literal Nat) : Clause Nat :=
  r.filter (· != l)

private theorem removed_set (r : Clause Nat) (l : Literal Nat) :
    (removeLiteral r l).toFinset = r.toFinset.erase l := by
  ext x
  simp [removeLiteral,and_comm]

private theorem minimal_by_deletion (f : Key) (r : Clause Nat) :
    r.toFinset ∈ minimal f ↔
      (∃ s ∈ f, s ⊆ r.toFinset) ∧ ∀ l ∈ r, ¬ ∃ s ∈ f, s ⊆ (removeLiteral r l).toFinset := by
  constructor
  · intro need
    refine ⟨⟨r.toFinset,minimal_subset _ need,Finset.Subset.refl _⟩,?_⟩
    rintro l hl ⟨s,hs,sub⟩
    rw [removed_set] at sub
    exact (Finset.mem_filter.mp need).2 ⟨s,hs,Finset.ssubset_iff_subset_ne.mpr
      ⟨sub.trans (Finset.erase_subset ..),fun eq => Finset.notMem_erase _ _ (sub (eq.symm ▸ List.mem_toFinset.mpr hl))⟩⟩
  · rintro ⟨⟨s,hs,sub⟩,repairs⟩
    have noStrict : ¬ ∃ t ∈ f, t ⊂ r.toFinset := by
      rintro ⟨t,ht,strict⟩
      obtain ⟨l,hl,off⟩ := Finset.not_subset.mp strict.not_subset
      apply repairs l (List.mem_toFinset.mp hl)
      exact ⟨t,ht,by rw [removed_set]; exact Finset.subset_erase.mpr ⟨strict.subset,off⟩⟩
    have eq : s = r.toFinset := by
      by_contra different
      exact noStrict ⟨s,hs,Finset.ssubset_iff_subset_ne.mpr ⟨sub,different⟩⟩
    exact Finset.mem_filter.mpr ⟨eq ▸ hs,noStrict⟩

def repairsHold (cut : Cut) (p : Unate.Phases) (r : Clause Nat) (a : Nat → Bool) : Prop :=
  ∀ l ∈ r, (selected cut (removeLiteral r l) p.1).eval a = true ∨
    (selected cut (removeLiteral r l) p.2).eval a = true

theorem demand_iff (cut : Cut) (p : Unate.Phases) (r : Clause Nat) (a : Nat → Bool) :
    r.toFinset ∈ minimal (faces cut p (phaseOf cut.toFinset a)) ↔
      (selected cut r p.1).eval a = false ∧ (selected cut r p.2).eval a = false ∧ repairsHold cut p r a := by
  rw [minimal_by_deletion,← blocked_iff]
  have asTrue (b : Bool) : (¬ b = false) ↔ b = true := by cases b <;> simp
  simp only [← blocked_iff,not_and_or,asTrue,and_assoc,repairsHold]

private theorem minimal_subrow {f : Key} {r : Row} :
    (∃ s ∈ minimal f, s ⊆ r) ↔ ∃ s ∈ f, s ⊆ r := by
  constructor
  · rintro ⟨s,hs,sub⟩
    exact ⟨s,minimal_subset _ hs,sub⟩
  · rintro ⟨s,hs,sub⟩
    let relevant := f.filter fun t => t ⊆ r
    obtain ⟨t,ht,least⟩ := Finset.exists_min_image relevant Finset.card
      ⟨s,Finset.mem_filter.mpr ⟨hs,sub⟩⟩
    obtain ⟨listed,subT⟩ := Finset.mem_filter.mp ht
    refine ⟨t,Finset.mem_filter.mpr ⟨listed,?_⟩,subT⟩
    rintro ⟨v,hv,strict⟩
    exact (Nat.not_le_of_gt (Finset.card_lt_card strict))
      (least v (Finset.mem_filter.mpr ⟨hv,strict.subset.trans subT⟩))

theorem active_clause {cut : Cut} {g : Clause Nat} (scope : ∀ l ∈ g, l.1 ∈ cut) (a : Nat → Bool) :
    active (rowGuard cut.toFinset g) (phaseOf cut.toFinset a) ↔ g.eval a = false := by
  rw [Unate.clause_failed]
  constructor
  · intro on l hl
    let t : ↥cut.toFinset × Bool := (⟨l.1,List.mem_toFinset.mpr (scope l hl)⟩,l.2)
    have h := on t (mem_rowGuard.mpr (show forget t ∈ g from hl))
    cases v : a l.1 <;> cases s : l.2 <;> simp_all [phaseOf,t,Literal.eval]
  · intro no t ht yes
    have h := no (forget t) (mem_rowGuard.mp ht)
    change a t.1.val = t.2 at yes
    simp [forget,Literal.eval,yes] at h

theorem legal_iff_implications (cut : Cut) (p : Unate.Phases) (r g : Clause Nat)
    (scope : ∀ l ∈ g, l.1 ∈ cut) :
    Legal (faces cut p) ⟨r.toFinset,rowGuard cut.toFinset g⟩ ↔
      (∀ a, (selected cut r p.1).eval a = true → g.eval a = true) ∧
      (∀ a, (selected cut r p.2).eval a = true → g.eval a = true) := by
  constructor
  · intro legal
    have bad (a : Nat → Bool) (off : g.eval a = false) :=
      (blocked_iff cut p r a).mpr (minimal_subrow.mp (legal _ ((active_clause scope _).mpr off)))
    refine ⟨fun a yes => ?_,fun a yes => ?_⟩
    · exact Bool.eq_true_of_not_eq_false fun no => Bool.false_ne_true ((bad a no).1.symm.trans yes)
    · exact Bool.eq_true_of_not_eq_false fun no => Bool.false_ne_true ((bad a no).2.symm.trans yes)
  · rintro ⟨left,right⟩ b on
    let a := paste b (fun _ => false)
    have h : phaseOf cut.toFinset a = b := phaseOf_paste ..
    have off : g.eval a = false := (active_clause scope a).mp (h.symm ▸ on)
    have bad : (selected cut r p.1).eval a = false ∧ (selected cut r p.2).eval a = false := by
      refine ⟨Bool.eq_false_of_not_eq_true ?_,Bool.eq_false_of_not_eq_true ?_⟩
      · exact fun yes => Bool.false_ne_true (off.symm.trans (left a yes))
      · exact fun yes => Bool.false_ne_true (off.symm.trans (right a yes))
    exact h ▸ minimal_subrow.mpr ((blocked_iff cut p r a).mp bad)

def bodyOptions (cut : Cut) (p : Unate.Phases) : CNF Nat :=
  p.1.flatMap fun u => p.2.map fun v => ((outside cut u) ++ (outside cut v)).dedup

theorem bodyOptions_length (cut : Cut) (p : Unate.Phases) :
    (bodyOptions cut p).length = p.1.length * p.2.length := by
  rcases p with ⟨left,right⟩
  induction left with
  | nil => simp [bodyOptions]
  | cons u us ih =>
    change (bodyOptions cut (us,right)).length = us.length * right.length at ih
    change (right.map (fun v => ((outside cut u) ++ (outside cut v)).dedup) ++
      bodyOptions cut (us,right)).length = (us.length+1) * right.length
    rw [List.length_append,List.length_map,ih,Nat.add_mul]
    omega

theorem demanded_body_mem {cut : Cut} {p : Unate.Phases} {b : Context cut.toFinset}
    {r : Row} (hr : r ∈ minimal (faces cut p b)) :
    ∃ c ∈ bodyOptions cut p, c.toFinset = r := by
  obtain ⟨u,hu,v,hv,rfl⟩ := in_crossing.mp (minimal_subset _ hr)
  obtain ⟨c,hc,rfl⟩ := pack_member.mp hu
  obtain ⟨d,hd,rfl⟩ := pack_member.mp hv
  obtain ⟨uc,huc,rfl⟩ := List.mem_map.mp hc
  obtain ⟨vd,hvd,rfl⟩ := List.mem_map.mp hd
  refine ⟨_,List.mem_flatMap.mpr ⟨uc,(List.mem_filter.mp huc).1,
    List.mem_map_of_mem (List.mem_filter.mp hvd).1⟩,?_⟩
  ext l
  simp

end CanonicalResidual.ProjectionWidth.GuardCover.Symbolic
