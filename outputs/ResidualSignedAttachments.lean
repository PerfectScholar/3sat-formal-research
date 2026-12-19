import ResidualPivotChainIncidence
import ResidualUniformAutarky

/-! Private constant-size attachments balance signed incidence without changing the old relation. -/
namespace CanonicalResidual.SignedAttachments

open Cslib.Logic.PL DistinctSupports

def template : CNF (Fin 6) :=
  [[(5,true),(0,true),(1,false)], [(5,false),(0,true),(2,false)],
   [(5,true),(1,true),(2,false)], [(5,false),(1,true),(3,false)],
   [(5,true),(2,true),(3,false)], [(5,false),(2,true),(4,false)],
   [(5,true),(3,true),(4,false)], [(5,false),(3,true),(0,false)],
   [(5,true),(4,true),(0,false)], [(5,false),(4,true),(1,false)]]

def address (v : Nat) (i : Fin 6) : Nat := 6*v+i.val

def sourceName (v : Nat) : Nat := address v 5

def block (v : Nat) : CNF Nat := template.relabel (address v)

def attach (f : CNF Nat) : CNF Nat :=
  (f.relabel sourceName ++ f.distinctVars.flatMap block).dedup

theorem address_injective {u v : Nat} {i j : Fin 6} (same : address u i = address v j) :
    u = v ∧ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold address at same
  exact ⟨by omega, Fin.ext (by omega)⟩

theorem sourceName_injective : Function.Injective sourceName :=
  fun _ _ h => (address_injective h).1

@[simp] theorem address_mod (v : Nat) (i : Fin 6) : address v i % 6 = i.val := by
  have hi := i.isLt
  unfold address
  omega

@[simp] theorem source_mod (v : Nat) : sourceName v % 6 = 5 := address_mod v 5

private theorem template_distinct : DistinctThree template := by
  have all : (template.all fun r => decide (r.length = 3 ∧ (support r).card = 3) &&
      template.all (fun s => decide (support r = support s → r = s))) = true := by decide
  constructor
  · intro r hr
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all r hr)).1
  · intro r hr s hs
    exact of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all r hr)).2 s hs)

theorem block_distinct (v : Nat) : DistinctThree (block v) :=
  SupportBlindReduction.distinct_relabel _ (fun _ _ h => (address_injective h).2) _ template_distinct

private theorem template_center {r : Clause (Fin 6)} (hr : r ∈ template) :
    (5 : Fin 6) ∈ support r := by
  have check : template.all (fun q => decide ((5 : Fin 6) ∈ support q)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp check r hr)

private theorem template_marker {r : Clause (Fin 6)} (hr : r ∈ template) (b : Bool) :
    ∃ l ∈ r, l.1.val < 5 ∧ l.2 = b := by
  have check (b : Bool) : (template.all fun q =>
      q.any fun l => decide (l.1.val < 5 ∧ l.2 = b)) = true := by cases b <;> decide
  obtain ⟨l,hl,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp (check b) r hr)
  exact ⟨l,hl,of_decide_eq_true h⟩

theorem block_center {v : Nat} {r : Clause Nat} (hr : r ∈ block v) :
    sourceName v ∈ support r := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [SupportBlindReduction.support_relabel]
  exact Finset.mem_image.mpr ⟨5,template_center hq,rfl⟩

theorem block_marker {v : Nat} {r : Clause Nat} (hr : r ∈ block v) (b : Bool) :
    ∃ l ∈ r, l.1 % 6 < 5 ∧ l.2 = b := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,small,sign⟩ := template_marker hq b
  exact ⟨(address v l.1,l.2),List.mem_map_of_mem hl, by simpa,sign⟩

theorem block_name {v w : Nat} {r : Clause Nat} (hr : r ∈ block v) (used : w ∈ support r) :
    ∃ i : Fin 6, w = address v i := by
  obtain ⟨q,_hq,rfl⟩ := List.mem_map.mp hr
  rw [SupportBlindReduction.support_relabel] at used
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp used
  exact ⟨i,rfl⟩

private theorem in_source {f : CNF Nat} {r : Clause Nat}
    (hr : r ∈ f.relabel sourceName) {w : Nat} (used : w ∈ support r) :
    ∃ v ∈ f.distinctVars, w = sourceName v := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  rw [SupportBlindReduction.support_relabel] at used
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp used
  obtain ⟨l,hl,same⟩ := support_mem.mp hv
  exact ⟨v,CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨q,hq,l.2,by simpa [← same] using hl⟩),rfl⟩

theorem row_cases {f : CNF Nat} {r : Clause Nat} (hr : r ∈ attach f) :
    r ∈ f.relabel sourceName ∨ ∃ v ∈ f.distinctVars, r ∈ block v := by
  rcases List.mem_append.mp (List.mem_dedup.mp hr) with old | added
  · exact Or.inl old
  · exact Or.inr (List.mem_flatMap.mp added)

theorem attached_row {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) {r : Clause Nat}
    (hr : r ∈ block v) : r ∈ attach f :=
  List.mem_dedup.mpr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,hr⟩))

theorem source_row {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f.relabel sourceName) :
    r ∈ attach f := List.mem_dedup.mpr (List.mem_append_left _ hr)

private theorem incompatible {f : CNF Nat} {v : Nat} {a b : Clause Nat}
    (old : a ∈ f.relabel sourceName) (new : b ∈ block v) : support a ≠ support b := by
  intro same
  obtain ⟨l,hl,small,_⟩ := block_marker new true
  have uses : l.1 ∈ support a := same.symm ▸ support_mem.mpr ⟨l,hl,rfl⟩
  obtain ⟨u,_,eq⟩ := in_source old uses
  simp [eq] at small

theorem attach_distinct {f : CNF Nat} (shape : DistinctThree f) : DistinctThree (attach f) := by
  have sources := SupportBlindReduction.distinct_relabel sourceName sourceName_injective f shape
  constructor
  · intro r hr
    rcases row_cases hr with old | ⟨v,_,added⟩
    · exact sources.1 r old
    · exact (block_distinct v).1 r added
  · intro a ha b hb same
    rcases row_cases ha with oldA | ⟨u,_,newA⟩
    · rcases row_cases hb with oldB | ⟨v,_,newB⟩
      · exact sources.2 a oldA b oldB same
      · exact (incompatible oldA newB same).elim
    · rcases row_cases hb with oldB | ⟨v,_,newB⟩
      · exact (incompatible oldB newA same.symm).elim
      · have inB : sourceName u ∈ support b := same ▸ block_center newA
        obtain ⟨j,eq⟩ := block_name newB inB
        have uv : u = v := (address_injective eq).1
        subst v
        exact (block_distinct u).2 a newA b newB same

theorem attach_nodup (f : CNF Nat) : (attach f).Nodup :=
  List.nodup_dedup _

private theorem template_two (i : Fin 6) (b : Bool) :
    ∃ r ∈ template, ∃ s ∈ template, r ≠ s ∧ (i,b) ∈ r ∧ (i,b) ∈ s := by
  let selected := template.filter fun r => decide ((i,b) ∈ r)
  have enough : 2 ≤ selected.length := by
    have check : ∀ (j : Fin 6) (sign : Bool),
        2 ≤ (template.filter fun r => decide ((j,sign) ∈ r)).length := by decide
    exact check i b
  have unique : selected.Nodup := (show template.Nodup by decide).sublist List.filter_sublist
  cases eq : selected with
  | nil => simp [eq] at enough
  | cons r tail =>
    cases tail with
    | nil => simp [eq] at enough
    | cons s rest =>
      have hr : r ∈ selected := by rw [eq]; simp
      have hs : s ∈ selected := by rw [eq]; simp
      have apart : r ≠ s := by
        intro same
        rw [eq] at unique
        exact (List.nodup_cons.mp unique).1 (by simp [same])
      obtain ⟨rm,rl⟩ := List.mem_filter.mp hr
      obtain ⟨sm,sl⟩ := List.mem_filter.mp hs
      exact ⟨r,rm,s,sm,apart,of_decide_eq_true rl,of_decide_eq_true sl⟩

private theorem block_two (v : Nat) (i : Fin 6) (b : Bool) :
    ∃ r ∈ block v, ∃ s ∈ block v, r ≠ s ∧ (address v i,b) ∈ r ∧ (address v i,b) ∈ s := by
  obtain ⟨r,hr,s,hs,apart,rl,sl⟩ := template_two i b
  let relit (l : Literal (Fin 6)) : Literal Nat := (address v l.1,l.2)
  have injective : Function.Injective relit :=
    fun l m h => Prod.ext (address_injective (congrArg Prod.fst h)).2
      (congrArg (fun x : Literal Nat => x.2) h)
  refine ⟨r.map relit,List.mem_map_of_mem hr,s.map relit,List.mem_map_of_mem hs,?_,
    List.mem_map_of_mem rl,List.mem_map_of_mem sl⟩
  exact fun same => apart ((List.map_inj_right injective).mp same)

theorem vars_address (f : CNF Nat) {w : Nat} (used : w ∈ (attach f).vars) :
    ∃ v ∈ f.distinctVars, ∃ i : Fin 6, w = address v i := by
  obtain ⟨c,hc,sign,lit⟩ := CNF.mem_vars.mp used
  have inScope : w ∈ support c := support_mem.mpr ⟨(w,sign),lit,rfl⟩
  rcases row_cases hc with old | ⟨v,hv,new⟩
  · obtain ⟨v,hv,eq⟩ := in_source old inScope
    exact ⟨v,hv,5,eq⟩
  · exact ⟨v,hv,block_name new inScope⟩

theorem address_occurs {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) (i : Fin 6) :
    address v i ∈ (attach f).vars := by
  obtain ⟨r,hr,_,_,_,used,_⟩ := block_two v i true
  exact CNF.mem_vars.mpr ⟨r,attached_row hv hr,true,used⟩

theorem two_distinct_signed_rows (f : CNF Nat) {w : Nat} (used : w ∈ (attach f).vars) (b : Bool) :
    ∃ r ∈ attach f, ∃ s ∈ attach f, r ≠ s ∧ (w,b) ∈ r ∧ (w,b) ∈ s := by
  obtain ⟨v,hv,i,rfl⟩ := vars_address f used
  obtain ⟨r,hr,s,hs,apart,rl,sl⟩ := block_two v i b
  exact ⟨r,attached_row hv hr,s,attached_row hv hs,apart,rl,sl⟩

theorem attach_count (f : CNF Nat) {w : Nat} (used : w ∈ (attach f).vars) (b : Bool) :
    2 ≤ (BoundedPivot.signedRows (attach f) w b).length := by
  obtain ⟨r,hr,s,hs,apart,rl,sl⟩ := two_distinct_signed_rows f used b
  have memR : r ∈ BoundedPivot.signedRows (attach f) w b := List.mem_filter.mpr ⟨hr,decide_eq_true rl⟩
  have memS : s ∈ BoundedPivot.signedRows (attach f) w b := List.mem_filter.mpr ⟨hs,decide_eq_true sl⟩
  by_contra! short
  have pos := List.length_pos_of_mem memR
  obtain ⟨c,only⟩ := List.length_eq_one_iff.mp (show (BoundedPivot.signedRows (attach f) w b).length = 1 by omega)
  rw [only] at memR memS
  exact apart ((List.mem_singleton.mp memR).trans (List.mem_singleton.mp memS).symm)

theorem clause_no_opposite {r : Clause Nat} (width : r.length = 3)
    (names : (support r).card = 3) (v : Nat) : ¬ ((v,true) ∈ r ∧ (v,false) ∈ r) := by
  have unique : (r.map Prod.fst).Nodup := List.nodup_iff_length_dedup_eq.mpr (by
    rw [← List.card_toFinset, List.length_map]
    exact names.trans width.symm)
  rintro ⟨hp,hn⟩
  obtain ⟨i,hi⟩ := List.get_of_mem hp
  obtain ⟨j,hj⟩ := List.get_of_mem hn
  let ti : Fin (r.map Prod.fst).length := ⟨i.val,by simp⟩
  let tj : Fin (r.map Prod.fst).length := ⟨j.val,by simp⟩
  have atI : (r.map Prod.fst).get ti = v := by
    change (r.map Prod.fst)[i.val] = _
    rw [List.getElem_map]
    exact congrArg Prod.fst hi
  have atJ : (r.map Prod.fst).get tj = v := by
    change (r.map Prod.fst)[j.val] = _
    rw [List.getElem_map]
    exact congrArg Prod.fst hj
  have eq : ti = tj := unique.get_inj_iff.mp (atI.trans atJ.symm)
  have ij : i = j := Fin.ext (congrArg (fun x : Fin (r.map Prod.fst).length => x.val) eq)
  rw [← ij, hi] at hj
  simp at hj

theorem fixed_of_shape {f : CNF Nat} (shape : DistinctThree f) :
    PivotChainClosure.fixed (attach f) := by
  have out := attach_distinct shape
  apply PivotChainClosure.fixed_of_two_each _ (NAEChain.Rewrite.pairFree_of_distinct out)
  · intro v r hr
    exact clause_no_opposite (out.1 r hr).1 (out.1 r hr).2 v
  · exact fun _ used b => attach_count f used b

theorem attach_clause_bound (f : CNF Nat) :
    (attach f).length ≤ f.length + 10*f.distinctVars.length := by
  have blocks (vs : List Nat) : (vs.flatMap block).length = 10*vs.length := by
    induction vs with
    | nil => rfl
    | cons v vs ih =>
      have one : (block v).length = 10 := rfl
      rw [List.flatMap_cons, List.length_append, one, ih, List.length_cons]
      omega
  have old : (f.relabel sourceName).length = f.length := List.length_map _
  unfold attach
  simpa only [List.length_append,old,blocks] using
    (List.dedup_sublist (f.relabel sourceName ++ f.distinctVars.flatMap block)).length_le

private theorem source_div (v : Nat) : sourceName v / 6 = v := by
  change (6*v+5)/6 = v
  omega

def lift (a : Nat → Bool) (w : Nat) : Bool := if w % 6 = 5 then a (w/6) else true

theorem lift_source (a : Nat → Bool) (v : Nat) : lift a (sourceName v) = a v := by
  simp [lift,source_div]

theorem lift_eval {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (attach f).eval (lift a) = true := by
  have core : (f.relabel sourceName).eval (lift a) = true := by
    rw [CNF.eval_relabel, show lift a ∘ sourceName = a from funext (lift_source a)]
    exact model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases row_cases hr with old | ⟨v,_hv,new⟩
  · exact (CNF.eval_eq_true_iff ..).mp core r old
  · obtain ⟨l,hl,small,sign⟩ := block_marker new true
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by
      simp [lift,show l.1 % 6 ≠ 5 by omega,sign]⟩

theorem attach_exact (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v, b (sourceName v) = a v) ∧ (attach f).eval b = true := by
  constructor
  · intro model
    exact ⟨lift a,lift_source a,lift_eval model⟩
  · rintro ⟨b,agrees,model⟩
    have core : (f.relabel sourceName).eval b = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp model r (source_row hr)
    rwa [CNF.eval_relabel, show b ∘ sourceName = a from funext agrees] at core

theorem attach_sat (f : CNF Nat) : (attach f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,model⟩
    exact ⟨b ∘ sourceName,(attach_exact f (b ∘ sourceName)).mpr ⟨b,fun _ => rfl,model⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,_,holds⟩ := (attach_exact f a).mp model
    exact ⟨b,holds⟩

end CanonicalResidual.SignedAttachments

#print axioms CanonicalResidual.SignedAttachments.attach_distinct
#print axioms CanonicalResidual.SignedAttachments.two_distinct_signed_rows
#print axioms CanonicalResidual.SignedAttachments.fixed_of_shape
#print axioms CanonicalResidual.SignedAttachments.attach_exact
#print axioms CanonicalResidual.SignedAttachments.attach_clause_bound
