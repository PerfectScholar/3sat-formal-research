import ResidualNonGrowingPivotDegrees
import ResidualNonGrowingPivotReplay
import ResidualDenseLinearPadding

namespace CanonicalResidual.NonGrowingPivot.FixedPoint

open Cslib.Logic.PL
open DenseLinearPadding (home localName)
open ThreeLiteralClosure (alphabet ordered in_ordered alphabet_contains)
open GuardSupport.SourceProjection (tidy)

set_option maxHeartbeats 1150000

/-- Use the satisfiable fixed-point replay as a local block with a free first name. -/
abbrev table : CNF Nat := Replay.satCore

def block (v : Nat) : CNF Nat := table.relabel (localName v)

def pad (f : CNF Nat) : CNF Nat := f.relabel home ++ f.distinctVars.flatMap block

private def localAssignment (b : Bool) (k : Nat) : Bool :=
  if k = 0 then b else if b then k == 1 else decide (k ≤ 2)

private theorem localAssignment_sat (b : Bool) : table.eval (localAssignment b) = true := by
  cases b <;> decide +kernel

private def withAuxiliaries (root first second third : Bool) (k : Nat) : Bool :=
  match k with
  | 0 => root
  | 1 => first
  | 2 => second
  | _ => third

/-- Unlike a uniform off-source autarky, the witness must depend on the root value. -/
theorem no_independent_auxiliaries (first second third : Bool) :
    ¬ (table.eval (withAuxiliaries false first second third) = true ∧
       table.eval (withAuxiliaries true first second third) = true) := by
  cases first <;> cases second <;> cases third <;> decide +kernel

private def extend (a : Nat → Bool) (v : Nat) : Bool :=
  localAssignment (a (v / 16)) (v % 16)

private theorem extend_local (a : Nat → Bool) (v : Nat) {k : Nat} (small : k < 16) :
    extend a (localName v k) = localAssignment (a v) k := by
  have quotient : localName v k / 16 = v := by unfold localName home; omega
  have remainder : localName v k % 16 = k := by unfold localName home; omega
  simp only [extend,quotient,remainder]

private theorem extend_home (a : Nat → Bool) (v : Nat) : extend a (home v) = a v := by
  simpa [localName,localAssignment] using extend_local a v (show 0 < 16 by decide)

private theorem table_range {r : Clause Nat} (hr : r ∈ table) {l : Literal Nat}
    (hl : l ∈ r) : l.1 < 4 := by
  have checked : table.all (fun q => q.all fun p => decide (p.1 < 4)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) l hl)

private theorem table_width {r : Clause Nat} (hr : r ∈ table) : r.length = 3 := by
  have checked : table.all (fun q => decide (q.length = 3)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked r hr)

private theorem table_no_opposite {r : Clause Nat} (hr : r ∈ table) {l : Literal Nat}
    (hl : l ∈ r) : PropagationRepair.opposite l ∉ r := by
  have checked : table.all (fun q => q.all fun p => !q.contains (PropagationRepair.opposite p)) =
      true := by decide +kernel
  simpa using List.all_eq_true.mp (List.all_eq_true.mp checked r hr) l hl

private theorem table_extensional {r q : Clause Nat} (hr : r ∈ table) (hq : q ∈ table)
    (same : ∀ l, l ∈ r ↔ l ∈ q) : r = q := by
  have checked : table.all (fun r => table.all fun q =>
      (r == q) || !(r.all q.contains && q.all r.contains)) = true := by decide +kernel
  have both : (r.all q.contains && q.all r.contains) = true := by
    exact Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun l hl =>
      List.contains_iff_mem.mpr ((same l).mp hl)),List.all_eq_true.mpr (fun l hl =>
      List.contains_iff_mem.mpr ((same l).mpr hl))⟩
  simpa [both] using List.all_eq_true.mp (List.all_eq_true.mp checked r hr) q hq

private theorem table_count {k : Nat} (small : k < 4) (b : Bool) :
    ((table.filter fun r => r.contains (k,b)).toFinset).card = 3 := by
  have checked : (List.range 4).all (fun k => ([(false : Bool),true]).all fun b =>
    decide (((table.filter fun r => r.contains (k,b)).toFinset).card = 3)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp checked k (List.mem_range.mpr small)) b (by cases b <;> simp))

private theorem rename_injective (v : Nat) :
    Function.Injective (fun l : Literal Nat => (localName v l.1,l.2)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have ⟨names,signs⟩ := Prod.mk.inj eq
  have same : i = j := Nat.add_left_cancel names
  exact Prod.ext same signs

private theorem mem_renamed {v : Nat} {r : Clause Nat} {l : Literal Nat} :
    (localName v l.1,l.2) ∈ r.relabel (localName v) ↔ l ∈ r := by
  constructor
  · intro inside
    obtain ⟨k,hk,same⟩ := List.mem_map.mp inside
    rwa [rename_injective v same] at hk
  · intro inside
    exact List.mem_map.mpr ⟨l,inside,rfl⟩

theorem pad_pointwise (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool, b ∘ home = a ∧ (pad f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,agreement,sat⟩
    have main : (f.relabel home).eval b = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp sat r (List.mem_append_left _ hr)
    rwa [CNF.eval_relabel,agreement] at main
  · intro sat
    have agreement : extend a ∘ home = a := funext (extend_home a)
    refine ⟨extend a,agreement,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with original | added
    · have main : (f.relabel home).eval (extend a) = true := by
        rwa [CNF.eval_relabel,agreement]
      exact (CNF.eval_eq_true_iff ..).mp main r original
    · obtain ⟨v,_,inBlock⟩ := List.mem_flatMap.mp added
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inBlock
      obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp
        ((CNF.eval_eq_true_iff ..).mp (localAssignment_sat (a v)) q hq)
      refine (Clause.eval_eq_true_iff ..).mpr ⟨(localName v l.1,l.2),mem_renamed.mpr hl,?_⟩
      change extend a (localName v l.1) = l.2
      rw [extend_local a v ((table_range hq hl).trans (by decide))]
      exact yes

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b ∘ home,(pad_pointwise f _).mp ⟨b,rfl,hb⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (pad_pointwise f a).mpr ha
    exact ⟨b,hb⟩

theorem pad_row_count (f : CNF Nat) : (pad f).length = f.length + 8 * f.distinctVars.length := by
  have each (v : Nat) : (block v).length = 8 := rfl
  simp [pad,CNF.relabel,List.length_flatMap,each,List.map_const',List.sum_replicate,Nat.mul_comm]

private theorem pad_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ pad f, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with main | extra
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp main
    simpa [Clause.relabel] using width q hq
  · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp extra
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp inside
    simpa [Clause.relabel] using (table_width hq).le

private theorem name_origin {f : CNF Nat} {w : Nat} (used : w ∈ (pad f).vars) :
    ∃ v ∈ f.distinctVars, ∃ k < 4, w = localName v k := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hr with original | added
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp original
    obtain ⟨⟨v,c⟩,h,eq⟩ := List.mem_map.mp hl
    have name : home v = w := congrArg Prod.fst eq
    exact ⟨v,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,c,h⟩),0,by decide,
      by simpa [localName] using name.symm⟩
  · obtain ⟨v,hv,h⟩ := List.mem_flatMap.mp added
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,inside,eq⟩ := List.mem_map.mp hl
    exact ⟨v,hv,l.1,table_range hq inside,(congrArg Prod.fst eq).symm⟩

private def imageRow (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  ordered (alphabet (tidy f)) r.dedup

private theorem imageRow_source {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f)
    (plain : SignedPropagationSubstitution.tautology r = false) : r.dedup ∈ tidy f := by
  exact List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [plain]⟩,rfl⟩

private theorem imageRow_mem {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f)
    (plain : SignedPropagationSubstitution.tautology r = false) :
    imageRow f r ∈ normalize f :=
  List.mem_dedup.mpr (List.mem_map.mpr ⟨r.dedup,imageRow_source hr plain,rfl⟩)

private theorem imageRow_literal {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f)
    (plain : SignedPropagationSubstitution.tautology r = false) (l : Literal Nat) :
    l ∈ imageRow f r ↔ l ∈ r := by
  constructor
  · exact fun h => List.mem_dedup.mp (in_ordered.mp h).2
  · intro h
    have inside := List.mem_dedup.mpr h
    exact in_ordered.mpr ⟨alphabet_contains (imageRow_source hr plain) inside,inside⟩

private theorem relabeled_table_plain (v : Nat) {r : Clause Nat} (hr : r ∈ table) :
    SignedPropagationSubstitution.tautology (r.relabel (localName v)) = false := by
  rw [Bool.eq_false_iff]
  intro yes
  obtain ⟨l,hl,hflip⟩ := List.any_eq_true.mp yes
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  have flipped : PropagationRepair.opposite k ∈ r := mem_renamed.mp
    (List.contains_iff_mem.mp hflip)
  exact table_no_opposite hr hk flipped

private theorem relabeled_in_pad {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars)
    {r : Clause Nat} (hr : r ∈ table) : r.relabel (localName v) ∈ pad f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨r,hr,rfl⟩⟩)

theorem degree_after_normalize {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars)
    {k : Nat} (hk : k < 4) (b : Bool) :
    3 ≤ signedDegree (normalize (pad f)) (localName v k) b := by
  let source := (table.filter fun r => r.contains (k,b)).toFinset
  let target := (normalize (pad f)).filter fun r => r.contains (localName v k,b)
  let transform (r : Clause Nat) := imageRow (pad f) (r.relabel (localName v))
  have provenance {r : Clause Nat} (h : r ∈ source) : r ∈ table ∧ (k,b) ∈ r := by
    obtain ⟨hr,seen⟩ := List.mem_filter.mp (List.mem_toFinset.mp h)
    exact ⟨hr,List.contains_iff_mem.mp seen⟩
  have literal {r : Clause Nat} (h : r ∈ table) (l : Literal Nat) :
      (localName v l.1,l.2) ∈ transform r ↔ l ∈ r :=
    (imageRow_literal (relabeled_in_pad hv h) (relabeled_table_plain v h) _).trans mem_renamed
  have inj : Set.InjOn transform source := by
    intro r hr q hq eq
    have first := (provenance hr).1
    have second := (provenance hq).1
    apply table_extensional first second
    intro l
    rw [← literal first l,← literal second l,eq]
  have contained : source.image transform ⊆ target.toFinset := by
    intro r hr
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨listed,seen⟩ := provenance hq
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨imageRow_mem (relabeled_in_pad hv listed) (relabeled_table_plain v listed),
        List.contains_iff_mem.mpr ((literal listed (k,b)).mpr seen)⟩)
  have bound := (Finset.card_le_card contained).trans (List.toFinset_card_le target)
  rw [Finset.card_image_of_injOn inj,table_count hk b] at bound
  exact bound

theorem pad_fixed (f : CNF Nat) : pick (normalize (pad f)) = none := by
  apply (pick_none_iff_degrees (normalize_plain _)).mpr
  intro w used
  obtain ⟨r,hr,b,inside⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp used)
  obtain ⟨q,hq,seen⟩ := List.mem_flatten.mp
    (normalize_subset_literals (pad f) (List.mem_flatten.mpr ⟨r,hr,inside⟩))
  obtain ⟨v,hv,k,hk,rfl⟩ := name_origin (CNF.mem_vars.mpr ⟨q,hq,b,seen⟩)
  have low := degree_after_normalize hv hk false
  have high := degree_after_normalize hv hk true
  omega

theorem pad_prepare (f : CNF Nat) : prepare (pad f) = normalize (pad f) :=
  prepare_eq_if_fixed (pad_fixed f)

theorem normalize_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ normalize f, r.length ≤ 3 := by
  intro r hr
  have unique := normalize_row_nodup f hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
  have sub : (ordered (alphabet (tidy f)) q.dedup).toFinset ⊆ q.toFinset := by
    intro l hl
    exact List.mem_toFinset.mpr (List.mem_dedup.mp (in_ordered.mp (List.mem_toFinset.mp hl)).2)
  rw [← List.toFinset_card_of_nodup unique]
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le _).trans
    (width q (List.mem_filter.mp hq).1))

theorem pad_residual_width {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 3) :
    ∀ r ∈ normalize (pad f), r.length ≤ 3 := normalize_width (pad_width width)

def Reachable (f : CNF Nat) : Prop :=
  ∃ source : CNF Nat, (∀ r ∈ source,r.length ≤ 3) ∧ prepare source = f

theorem pad_residual_reachable {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    Reachable (normalize (pad f)) := ⟨pad f,pad_width width,pad_prepare f⟩

end CanonicalResidual.NonGrowingPivot.FixedPoint
