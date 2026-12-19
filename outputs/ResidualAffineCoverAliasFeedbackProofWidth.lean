import ResidualResolution
import ResidualSemanticSupportSplitDerivation

namespace CanonicalResidual.SemanticSupport.FeedbackWidth

open Cslib.Logic.PL Finset

set_option maxRecDepth 8500
set_option maxHeartbeats 1500000

abbrev Proof (input : Fact Nat → Prop) := Derivation input 4 6

def Agrees (pins : Clause Nat) (a : Nat → Bool) : Prop :=
  ∀ l ∈ pins,a l.1 = l.2

def guarded (pins : Clause Nat) (p : Fact Nat) : Fact Nat where
  scope := clauseScope pins ∪ p.scope
  holds a := Agrees pins a → p.holds a
  equalOn {a b} same := by
    have pinEq : Agrees pins a ↔ Agrees pins b := by
      constructor
      · intro yes l hl
        have name : l.1 ∈ clauseScope pins := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
        exact (same _ (mem_union_left _ name)).symm.trans (yes l hl)
      · intro yes l hl
        have name : l.1 ∈ clauseScope pins := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
        exact (same _ (mem_union_left _ name)).trans (yes l hl)
    have factEq := p.equalOn (fun x hx => same x (mem_union_right _ hx))
    exact imp_congr pinEq factEq

private theorem fits_guard {pins : Clause Nat} {p : Fact Nat}
    (small : pins.length ≤ 3) (width : p.scope.card ≤ 3) : (guarded pins p).scope.card ≤ 6 :=
  (card_union_le ..).trans (Nat.add_le_add ((clause_width _).trans small) width)

theorem weaken_with_guards {input : Fact Nat → Prop} {pins : Clause Nat} {p : Fact Nat}
    (small : pins.length ≤ 3) (width : p.scope.card ≤ 3) (proof : Proof input p) :
    Proof input (guarded pins p) := by
  refine .infer [p] (by change 1 ≤ 4; decide) (fits_guard small width) ?_ ?_
  · intro q here
    obtain rfl : q = p := by simpa using here
    exact proof
  · intro a known _
    exact known p List.mem_cons_self

theorem infer_guard {input : Fact Nat → Prop} {pins : Clause Nat} {p : Fact Nat}
    (small : pins.length ≤ 3) (width : p.scope.card ≤ 3)
    (items : List (Fact Nat)) (arity : items.length ≤ 4)
    (earlier : ∀ q ∈ items,Proof input (guarded pins q))
    (sound : ∀ a,Agrees pins a → (∀ q ∈ items,q.holds a) → p.holds a) :
    Proof input (guarded pins p) := by
  refine .infer (items.map (guarded pins)) (by simpa using arity) (fits_guard small width) ?_ ?_
  · intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    exact earlier r hr
  · intro a proved agrees
    exact sound a agrees fun q hq => proved (guarded pins q) (List.mem_map_of_mem hq) agrees

def rowFact (r : Row) : Fact Nat where
  scope := r.image Prod.fst
  holds a := ∃ l ∈ r,a l.1 = l.2
  equalOn same := by
    constructor
    · rintro ⟨l,hl,value⟩
      exact ⟨l,hl,(same _ (mem_image_of_mem Prod.fst hl)).symm.trans value⟩
    · rintro ⟨l,hl,value⟩
      exact ⟨l,hl,(same _ (mem_image_of_mem Prod.fst hl)).trans value⟩

theorem row_scope (r : Row) : (rowFact r).scope = r.image Prod.fst := rfl

theorem row_holds (r : Row) (a : Nat → Bool) :
    (rowFact r).holds a ↔ ∃ l ∈ r,a l.1 = l.2 := Iff.rfl

private theorem row_fits {r : Row} (small : r.card ≤ 2) : (rowFact r).scope.card ≤ 3 := by
  rw [row_scope]
  exact card_image_le.trans (small.trans (by decide))

private theorem side_size {f : Key} {v : Nat} {b : Bool}
    (width : ∀ r ∈ f,r.card ≤ 2) {d : Row} (found : d ∈ side f v b) : d.card ≤ 1 := by
  obtain ⟨r,hr,pivot,_,rfl⟩ := mem_side.mp found
  have proper : r.filter (fun l => l.1 ≠ v) ⊂ r := by
    refine (ssubset_iff_subset_ne).mpr ⟨filter_subset _ _,?_⟩
    intro eq
    have inFilter := eq.symm ▸ pivot
    exact (mem_filter.mp inFilter).2 rfl
  have less := (card_lt_card proper).trans_le (width _ hr)
  omega

private theorem project_width {f : Key} (width : ∀ r ∈ f,r.card ≤ 2) (v : Nat) :
    ∀ r ∈ project f v,r.card ≤ 2 := by
  intro d hd
  rcases mem_union.mp hd with old | joined
  · exact width d (mem_filter.mp old).1
  · obtain ⟨⟨p,hp,q,hq,rfl⟩,_⟩ := mem_resolvents.mp joined
    exact (card_union_le ..).trans (Nat.add_le_add (side_size width hp) (side_size width hq))

private theorem combine_rows {p q : Row} {v : Nat}
    (notPos : (v,false) ∉ p) (notNeg : (v,true) ∉ q)
    (a : Nat → Bool) (left : (rowFact p).holds a) (right : (rowFact q).holds a) :
    (rowFact (p.filter (fun l => l.1 ≠ v) ∪ q.filter (fun l => l.1 ≠ v))).holds a := by
  apply (row_holds _ _).mpr
  cases pin : a v
  · obtain ⟨l,hl,truth⟩ := (row_holds _ _).mp left
    have outside : l.1 ≠ v := by
      intro eq
      have val : l.2 = false := truth.symm.trans (eq ▸ pin)
      have same : l = (v,false) := Prod.ext eq val
      exact notPos (same ▸ hl)
    exact ⟨l,mem_union_left _ (mem_filter.mpr ⟨hl,outside⟩),truth⟩
  · obtain ⟨l,hl,truth⟩ := (row_holds _ _).mp right
    have outside : l.1 ≠ v := by
      intro eq
      have val : l.2 = true := truth.symm.trans (eq ▸ pin)
      have same : l = (v,true) := Prod.ext eq val
      exact notNeg (same ▸ hl)
    exact ⟨l,mem_union_right _ (mem_filter.mpr ⟨hl,outside⟩),truth⟩

private theorem project_proof {input : Fact Nat → Prop} {pins : Clause Nat} (small : pins.length ≤ 3)
    {f : Key} (width : ∀ r ∈ f,r.card ≤ 2) (v : Nat)
    (earlier : ∀ r ∈ f,Proof input (guarded pins (rowFact r))) :
    ∀ r ∈ project f v,Proof input (guarded pins (rowFact r)) := by
  intro d hd
  rcases mem_union.mp hd with old | joined
  · exact earlier d (mem_filter.mp old).1
  · obtain ⟨⟨p,hp,q,hq,rfl⟩,_⟩ := mem_resolvents.mp joined
    obtain ⟨r,hr,_,notPos,rfl⟩ := mem_side.mp hp
    obtain ⟨s,hs,_,notNeg,rfl⟩ := mem_side.mp hq
    refine infer_guard small (row_fits (project_width width v _ hd))
      [rowFact r,rowFact s] (by change 2 ≤ 4; decide) ?_ ?_
    · intro fact onList
      simp only [List.mem_cons,List.not_mem_nil,or_false] at onList
      rcases onList with rfl | rfl
      · exact earlier r hr
      · exact earlier s hs
    · intro a _ known
      exact combine_rows notPos notNeg a (known _ (by simp)) (known _ (by simp))

private theorem scope_empty_outside {f : Key} {p : Fact Nat} {r : Row}
    (all : vars f ⊆ p.scope) (row : r ∈ f) : (rowFact r).scope ⊆ p.scope := by
  rw [row_scope]
  intro v hv
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hv
  exact all (CanonicalResidual.mem_vars.mpr ⟨r,row,l.2,by simpa using hl⟩)

private theorem conclude_on_scope {input : Fact Nat → Prop} {pins : Clause Nat}
    (small : pins.length ≤ 3) {f : Key} {p : Fact Nat} (width : p.scope.card ≤ 3)
    (all : vars f ⊆ p.scope) (earlier : ∀ r ∈ f,Proof input (guarded pins (rowFact r)))
    (entails : ∀ a,Holds a f → p.holds a) : Proof input (guarded pins p) := by
  classical
  let items := f.toList.map fun r => guarded pins (rowFact r)
  have inside (q : Fact Nat) (haveQ : q ∈ items) : q.scope ⊆ (guarded pins p).scope := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp haveQ
    have sub := scope_empty_outside all (mem_toList.mp hr)
    intro x hx
    exact (mem_union.mp hx).elim (mem_union_left _) (fun h => mem_union_right _ (sub h))
  have joined := derive_conjunction (input := input) (by decide : 2 ≤ 4) (fits_guard small width) items inside
    (fun q hq => by
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact earlier r (mem_toList.mp hr))
  refine .infer [conjunction (guarded pins p).scope items inside]
    (by change 1 ≤ 4; decide) (fits_guard small width) ?_ ?_
  · intro q hq
    obtain rfl : q = conjunction (guarded pins p).scope items inside := by simpa using hq
    exact joined
  · intro a proved agree
    apply entails a
    intro r hr
    have premise := proved _ List.mem_cons_self (guarded pins (rowFact r))
      (List.mem_map_of_mem (mem_toList.mpr hr))
    exact (row_holds _ _).mp (premise agree)

private theorem key_consequence {input : Fact Nat → Prop} {pins : Clause Nat} (small : pins.length ≤ 3)
    {p : Fact Nat} (width : p.scope.card ≤ 3) (f : Key)
    (rows : ∀ r ∈ f,r.card ≤ 2) (earlier : ∀ r ∈ f,Proof input (guarded pins (rowFact r)))
    (entails : ∀ a,Holds a f → p.holds a) : Proof input (guarded pins p) := by
  by_cases inside : vars f ⊆ p.scope
  · exact conclude_on_scope small width inside earlier entails
  · obtain ⟨v,used,outside⟩ := not_subset.mp inside
    have smaller : (vars (project f v) \ p.scope).card < (vars f \ p.scope).card := by
      have hsub : vars (project f v) \ p.scope ⊆ (vars f \ p.scope).erase v := by
        intro x hx
        obtain ⟨live,away⟩ := mem_sdiff.mp hx
        obtain ⟨ne,old⟩ := mem_erase.mp (vars_project_subset f v live)
        exact mem_erase.mpr ⟨ne,mem_sdiff.mpr ⟨old,away⟩⟩
      exact (card_le_card hsub).trans_lt (card_erase_lt_of_mem (mem_sdiff.mpr ⟨used,outside⟩))
    apply key_consequence small width (project f v) (project_width rows v) (project_proof small rows v earlier)
    intro a model
    obtain ⟨b,back⟩ := (holds_project a f v).mp model
    exact (p.equalOn (b := a) (fun x hx => by
      have ne : x ≠ v := fun eq => outside (eq ▸ hx)
      simp [LocalWitnessRepair.overwrite,ne])).mp (entails _ back)
termination_by (vars f \ p.scope).card

theorem binary_consequence {input : Fact Nat → Prop} {pins : Clause Nat} (small : pins.length ≤ 3)
    {p : Fact Nat} (width : p.scope.card ≤ 3) {f : CNF Nat}
    (rows : ∀ r ∈ f,r.length ≤ 2)
    (earlier : ∀ r ∈ f,Proof input (guarded pins (clauseFact r)))
    (entails : ∀ a,f.eval a = true → p.holds a) : Proof input (guarded pins p) := by
  apply key_consequence small width (encode f) ?_ ?_ (fun a model => entails a ((holds_encode _ _).mp model))
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp hr).1
    exact (List.toFinset_card_le _).trans (rows _ (List.mem_toFinset.mp hq))
  · intro r hr
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp hr).1
    have qw := rows _ (List.mem_toFinset.mp hq)
    refine infer_guard small (row_fits ((List.toFinset_card_le _).trans qw))
      [clauseFact q] (by change 1 ≤ 4; decide) ?_ ?_
    · intro fact onList
      obtain rfl : fact = clauseFact q := by simpa using onList
      exact earlier q (List.mem_toFinset.mp hq)
    · intro a _ forced
      obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp (forced _ List.mem_cons_self)
      exact (row_holds _ _).mpr ⟨l,List.mem_toFinset.mpr hl,ok⟩

end CanonicalResidual.SemanticSupport.FeedbackWidth
