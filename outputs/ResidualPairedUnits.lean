import ResidualTwoTerminalSignedPruneNative

/-! Recover entailed units from binary clauses, then apply the existing unit propagation. -/
namespace CanonicalResidual.PairedUnits

open Cslib.Logic.PL Cslib.Complexity

abbrev Offer := Literal Nat × Literal Nat

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def orientations : Clause Nat → List Offer
  | [l,r] => [(l,r),(r,l)]
  | _ => []

def offers (f : CNF Nat) : List Offer := f.flatMap orientations

def forced (f : CNF Nat) : List (Literal Nat) :=
  let pool := offers f
  (pool.filter fun p => pool.contains (p.1,flip p.2)).map Prod.fst

def augment (f : CNF Nat) : CNF Nat := (forced f).map (fun l => [l]) ++ f

def reduce : CNF Nat → CNF Nat := CNF.unitPropagate ∘ augment

theorem forced_of_rows {f : CNF Nat} {l r : Literal Nat} (a : [l,r] ∈ f) (b : [l,flip r] ∈ f) :
    l ∈ forced f := by
  have offer : (l,r) ∈ offers f := List.mem_flatMap.mpr ⟨_,a,by simp [orientations]⟩
  have opposite : (l,flip r) ∈ offers f := List.mem_flatMap.mpr ⟨_,b,by simp [orientations]⟩
  have hit : (offers f).contains (l,flip r) = true := List.contains_iff_mem.mpr opposite
  exact List.mem_map.mpr ⟨(l,r),List.mem_filter.mpr ⟨offer,hit⟩,rfl⟩

private theorem orientations_eval {r : Clause Nat} {p : Offer} (listed : p ∈ orientations r)
    {a : Nat → Bool} (model : r.eval a = true) : p.1.eval a = true ∨ p.2.eval a = true := by
  cases r with
  | nil => simp [orientations] at listed
  | cons x rest =>
    cases rest with
    | nil => simp [orientations] at listed
    | cons y tail =>
      cases tail with
      | nil =>
        simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at listed
        have either : x.eval a = true ∨ y.eval a = true := by
          simpa [Clause.eval_cons,Bool.or_eq_true] using model
        rcases listed with rfl | rfl
        · exact either
        · exact either.symm
      | cons z zs => simp [orientations] at listed

theorem forced_holds {f : CNF Nat} {l : Literal Nat} (found : l ∈ forced f)
    {a : Nat → Bool} (model : f.eval a = true) : l.eval a = true := by
  obtain ⟨⟨x,y⟩,listed,rfl⟩ := List.mem_map.mp found
  obtain ⟨one,two⟩ := List.mem_filter.mp listed
  have valid {p : Offer} (hp : p ∈ offers f) : p.1.eval a = true ∨ p.2.eval a = true := by
    obtain ⟨r,hr,emitted⟩ := List.mem_flatMap.mp hp
    exact orientations_eval emitted ((CNF.eval_eq_true_iff ..).mp model r hr)
  rcases valid one with yes | right
  · exact yes
  rcases valid (List.contains_iff_mem.mp two) with yes | opposite
  · exact yes
  rcases y with ⟨v,b⟩
  cases b <;> simp [flip,Literal.eval] at right opposite <;> simp_all

theorem augment_eval (f : CNF Nat) (a : Nat → Bool) : (augment f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  rw [augment,CNF.eval_append,Bool.and_eq_true]
  refine ⟨And.right,fun saved => ⟨(CNF.eval_eq_true_iff ..).mpr ?_,saved⟩⟩
  intro r hr
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hr
  simpa [Clause.eval_cons] using forced_holds hl saved

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f.Satisfiable := by
  rw [reduce,Function.comp_apply,CNF.satisfiable_unitPropagate_iff]
  simp only [CNF.Satisfiable,augment_eval]

theorem reduce_eval (f : CNF Nat) (σ : Nat → Bool) :
    (reduce f).eval σ = f.eval (CNF.applyAssignList (augment f).unitTrail σ) := by
  simp only [reduce,Function.comp_apply,CNF.unitPropagate_eq_restrictList,CNF.eval_restrictList,augment_eval]

theorem offers_count (f : CNF Nat) : (offers f).length ≤ 2 * f.length := by
  have size (r : Clause Nat) : (orientations r).length ≤ 2 := by
    cases r with
    | nil => simp [orientations]
    | cons l ls => cases ls with
      | nil => simp [orientations]
      | cons x xs => cases xs <;> simp [orientations]
  unfold offers
  induction f with
  | nil => simp
  | cons r f ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have limit := size r
    omega

theorem forced_count (f : CNF Nat) : (forced f).length ≤ 2 * f.length := by
  simpa only [forced,List.length_map] using (List.length_filter_le (l := offers f) _).trans (offers_count f)

/-- If no literal of the trail satisfies a row, the row leaves a sublist in the residual. -/
theorem restrictList_carries {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f) (trail : List (Literal Nat))
    (avoid : ∀ l ∈ trail, l ∉ r) : ∃ q ∈ f.restrictList trail, q.Sublist r := by
  induction trail generalizing f r with
  | nil => exact ⟨r,hr,List.Sublist.refl _⟩
  | cons l tail ih =>
    let next := r.filter (· ≠ flip l)
    have present : next ∈ f.restrict l.1 l.2 := by
      refine CNF.mem_restrict.mpr ⟨r,hr,?_,rfl⟩
      exact avoid l List.mem_cons_self
    have sub : next.Sublist r := List.filter_sublist
    obtain ⟨q,hq,contained⟩ := ih present (fun x hx inside =>
      avoid x (List.mem_cons_of_mem _ hx) (sub.subset inside))
    exact ⟨q,hq,contained.trans sub⟩

theorem unit_in_trail {f : CNF Nat} (noEmpty : [] ∉ f.unitPropagate) {l : Literal Nat}
    (unit : [l] ∈ f) : l ∈ f.unitTrail := by
  by_contra missing
  obtain ⟨q,hq,sub⟩ := restrictList_carries unit f.unitTrail (by
    intro x hx hit
    exact missing (List.mem_singleton.mp hit ▸ hx))
  have remains : q ∈ f.unitPropagate := (CNF.unitPropagate_eq_restrictList f).symm ▸ hq
  have le : q.length ≤ 1 := by simpa using sub.length_le
  cases q with
  | nil => exact noEmpty remains
  | cons x xs =>
    have equal : (x :: xs).length = 1 := by simp at le ⊢; omega
    exact CNF.length_ne_one_of_mem_unitPropagate remains equal

theorem forced_in_trail {f : CNF Nat} (noEmpty : [] ∉ reduce f) {l : Literal Nat}
    (hl : l ∈ forced f) : l ∈ (augment f).unitTrail :=
  unit_in_trail noEmpty (List.mem_append_left _ (List.mem_map_of_mem hl))

private theorem flip_not_in_trail {f : CNF Nat} {l : Literal Nat} (found : l ∈ f.unitTrail) :
    flip l ∉ f.unitTrail := by
  intro other
  have good := CNF.applyAssignList_eq_of_nodup (CNF.unitTrail_nodup_vars f) (fun _ => false) found
  have bad := CNF.applyAssignList_eq_of_nodup (CNF.unitTrail_nodup_vars f) (fun _ => false) other
  rcases l with ⟨v,b⟩
  cases b <;> simp [flip] at good bad <;> simp_all

theorem consequence_in_trail {f : CNF Nat} (noEmpty : [] ∉ f.unitPropagate) {r : Clause Nat}
    {l : Literal Nat} (hr : r ∈ f) (unique : r.Nodup)
    (off : ∀ x ∈ r, x ≠ l → flip x ∈ f.unitTrail) : l ∈ f.unitTrail := by
  by_contra missing
  obtain ⟨q,seen,sub⟩ := restrictList_carries hr f.unitTrail (by
    intro x inTrail inRow
    by_cases same : x = l
    · exact missing (same ▸ inTrail)
    · exact flip_not_in_trail inTrail (off x inRow same))
  have contained : q.toFinset ⊆ {l} := by
    intro x hx
    apply Finset.mem_singleton.mpr
    by_contra ne
    have hxRow := List.mem_toFinset.mp hx
    have opposed := off x (sub.subset hxRow) ne
    have original : x.1 ∈ (f.restrictList f.unitTrail).vars := CNF.mem_vars.mpr ⟨q,seen,x.2,hxRow⟩
    have blocked := (Finset.mem_sdiff.mp (CNF.vars_restrictList_subset f f.unitTrail (List.mem_toFinset.mpr original))).2
    exact blocked (List.mem_toFinset.mpr (List.mem_map.mpr ⟨flip x,opposed,rfl⟩))
  have small := Finset.card_le_card contained
  rw [List.toFinset_card_of_nodup (sub.nodup unique),Finset.card_singleton] at small
  have present : q ∈ f.unitPropagate := (CNF.unitPropagate_eq_restrictList f).symm ▸ seen
  cases q with
  | nil => exact noEmpty present
  | cons x rest => exact CNF.length_ne_one_of_mem_unitPropagate present (by simp at small ⊢; omega)

open Cslib Turing.MultiTapeTM ComputableInPolyTime

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow
private abbrev encOffer := encPair encLit encLit
private abbrev encPool := encList encOffer

private theorem flip_poly : ComputableInPolyTime flip encLit encLit :=
  (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))

private theorem orientations_poly : ComputableInPolyTime orientations encRow encPool := by
  let lookup := listGetD (encA := encLit) (encL := encRow) (0,false)
  have first := lookup.comp (id'.prod (const (encOut := encUnary) 0))
  have second := lookup.comp (id'.prod (const (encOut := encUnary) 1))
  have pair : ComputableInPolyTime (fun r : Clause Nat =>
      [(r.getD 0 (0,false),r.getD 1 (0,false)),(r.getD 1 (0,false),r.getD 0 (0,false))]) encRow encPool :=
    cons' (first.prod second) (cons' (second.prod first) (const []))
  have two := beq (length_list encLit) (const (encOut := encUnary) 2)
  apply (two.ite pair (const [])).of_enc_eq
  intro r
  cases r with
  | nil => rfl
  | cons x rest => cases rest with
    | nil => rfl
    | cons y tail => cases tail <;> rfl

private theorem emit_forced_poly : ComputableInPolyTime
    (fun pool : List Offer => (pool.filter fun p => pool.contains (p.1,flip p.2)).map Prod.fst)
    encPool encRow := by
  let offer := snd encPool encOffer
  have check : ComputableInPolyTime (fun p : List Offer × Offer => p.1.contains (p.2.1,flip p.2.2))
      (encPair encPool encOffer) encBool :=
    contains (fst encPool encOffer) (offer.fst'.prod (flip_poly.comp offer.snd'))
  exact (map (fst encLit encLit)).comp (filterWithInput id' check)

theorem forced_poly : ComputableInPolyTime forced encCNF encRow :=
  emit_forced_poly.comp (NAE.listFlatMap_poly orientations_poly)

theorem augment_poly : ComputableInPolyTime augment encCNF encCNF :=
  listAppend' ((map (cons' id' (const []))).comp forced_poly) id'

theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF := Probe.unit_poly.comp augment_poly

end CanonicalResidual.PairedUnits

#print axioms CanonicalResidual.PairedUnits.augment_eval
#print axioms CanonicalResidual.PairedUnits.restrictList_carries
#print axioms CanonicalResidual.PairedUnits.forced_in_trail
#print axioms CanonicalResidual.PairedUnits.consequence_in_trail
#print axioms CanonicalResidual.PairedUnits.reduce_poly
