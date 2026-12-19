import ResidualSignedChoiceFixedRowsBoundary
import ResidualSignedChoiceReuseNative
import ResidualProbeNative

/-! Compile small signed Hall obstructions into clauses on the original variables. -/
namespace CanonicalResidual.SignedChoice.HallCuts

open Cslib.Logic.PL
open CanonicalResidual.SignedChoice.FixedRows (occurrenceRows mem_occurrenceRows)

abbrev Query := CNF Nat × List Nat

def neighborhood (q : Query) (pins : Pins) : List Nat :=
  (q.2.filter (fun i => served pins (q.1.getD i []))).dedup

theorem mem_neighborhood {q : Query} {pins : Pins} {i : Nat} :
    i ∈ neighborhood q pins ↔ i ∈ q.2 ∧ ∃ l ∈ pins,l ∈ q.1.getD i [] := by
  simp [neighborhood,served_exact]

def deficient (q : Query) (pins : Pins) : Bool :=
  decide ((names pins).dedup.length = pins.length) && decide ((neighborhood q pins).length < pins.length)

theorem deficient_exact {q : Query} {pins : Pins} : deficient q pins = true ↔
    (names pins).Nodup ∧ (neighborhood q pins).toFinset.card < pins.length := by
  have card : (neighborhood q pins).toFinset.card = (neighborhood q pins).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [deficient,Bool.and_eq_true_iff,decide_eq_true_eq,decide_eq_true_eq,card]
  have equal : (names pins).dedup.length = pins.length ↔ (names pins).Nodup := by
    simpa only [names,List.length_map] using (List.nodup_iff_length_dedup_eq (l := names pins)).symm
  rw [equal]

def Compatible (q : Query) (a : Nat → Bool) : Prop :=
  ∃ row : Active q.1 → Nat, Function.Injective row ∧
    ∀ v,row v ∈ occurrenceRows q.1 q.2 (v.val,a v.val)

def denial (pins : Pins) : Clause Nat := pins.map Std.Sat.Literal.negate

theorem denial_false_iff {pins : Pins} {a : Nat → Bool} :
    (denial pins).eval a = false ↔ ∀ l ∈ pins,a l.1 = l.2 := by
  rw [Bool.eq_false_iff]
  constructor
  · intro no l used
    cases ls : l.2 <;> cases av : a l.1
    · rfl
    · exact (no ((Clause.eval_eq_true_iff ..).mpr ⟨l.negate,List.mem_map_of_mem used,by
          simp [Std.Sat.Literal.negate,ls,av]⟩)).elim
    · exact (no ((Clause.eval_eq_true_iff ..).mpr ⟨l.negate,List.mem_map_of_mem used,by
          simp [Std.Sat.Literal.negate,ls,av]⟩)).elim
    · rfl
  · intro all yes
    obtain ⟨l,present,good⟩ := (Clause.eval_eq_true_iff ..).mp yes
    obtain ⟨p,used,rfl⟩ := List.mem_map.mp present
    cases h : p.2 <;> simp [Std.Sat.Literal.negate,all p used,h] at good

theorem matching_neighbor_bound {q : Query} {a : Nat → Bool} (hasMatch : Compatible q a)
    {pins : Pins} (live : ∀ l ∈ pins,l.1 ∈ q.1.distinctVars) (unique : (names pins).Nodup)
    (polarity : ∀ l ∈ pins,a l.1 = l.2) : pins.length ≤ (neighborhood q pins).toFinset.card := by
  classical
  obtain ⟨row,injective,offered⟩ := hasMatch
  let pool := (names pins).toFinset
  have makeLive (v : {i : Nat // i ∈ pool}) : v.val ∈ q.1.distinctVars.toFinset := by
    obtain ⟨l,used,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp v.property)
    exact List.mem_toFinset.mpr (eq ▸ live l used)
  let toRow (v : {i : Nat // i ∈ pool}) := row ⟨v.val,makeLive v⟩
  have goes (v : {i : Nat // i ∈ pool}) : toRow v ∈ (neighborhood q pins).toFinset := by
    obtain ⟨l,used,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp v.property)
    have signed := polarity l used
    have hit := mem_occurrenceRows.mp (offered ⟨v.val,makeLive v⟩)
    rw [eq] at signed
    apply List.mem_toFinset.mpr
    apply mem_neighborhood.mpr
    refine ⟨hit.1,l,used,?_⟩
    have same : (v.val,a v.val) = l := Prod.ext eq.symm signed
    exact same ▸ hit.2
  have bound : pool.card ≤ (neighborhood q pins).toFinset.card :=
    Finset.card_le_card_of_injective (f := fun v => ⟨toRow v,goes v⟩) (fun x y same =>
      Subtype.ext (congrArg (fun v : Active q.1 => v.val) (injective (congrArg Subtype.val same))))
  have sourceSize : pool.card = pins.length := by
    rw [List.toFinset_card_of_nodup unique]
    simp [names]
  omega

theorem compatible_validates {q : Query} {a : Nat → Bool} (hasMatch : Compatible q a)
    {pins : Pins} (live : ∀ l ∈ pins,l.1 ∈ q.1.distinctVars) (bad : deficient q pins = true) :
    (denial pins).eval a = true := by
  obtain ⟨unique,deficit⟩ := deficient_exact.mp bad
  by_contra cannot
  have agrees := denial_false_iff.mp (Bool.eq_false_iff.mpr cannot)
  exact (Nat.not_le_of_gt deficit) (matching_neighbor_bound hasMatch live unique agrees)

theorem new_rows_quota {f : CNF Nat} {old new : List Nat} {pins : Pins} {a : Nat → Bool}
    (hasMatch : Compatible (f,new) a) (live : ∀ l ∈ pins,l.1 ∈ f.distinctVars)
    (unique : (names pins).Nodup) (polarity : ∀ l ∈ pins,a l.1 = l.2) :
    pins.length - (neighborhood (f,old) pins).toFinset.card ≤
      ((neighborhood (f,new) pins).toFinset \ old.toFinset).card := by
  let before := (neighborhood (f,old) pins).toFinset
  let after := (neighborhood (f,new) pins).toFinset
  have deficient : pins.length - before.card ≤ (after \ before).card :=
    (Nat.sub_le_sub_right (matching_neighbor_bound hasMatch live unique polarity) _).trans (Finset.le_card_sdiff _ _)
  have same : after \ before = after \ old.toFinset := by
    ext i
    simp only [before,after,Finset.mem_sdiff,List.mem_toFinset,mem_neighborhood]
    refine ⟨fun ⟨chosen,notBefore⟩ => ⟨chosen,fun inOld => notBefore ⟨inOld,chosen.2⟩⟩,
      fun ⟨chosen,notOld⟩ => ⟨chosen,fun inBefore => notOld inBefore.1⟩⟩
  exact same ▸ deficient

def alphabet (f : CNF Nat) : Pins := f.distinctVars.flatMap (fun v => [(v,false),(v,true)])

theorem alphabet_exact {f : CNF Nat} {l : Literal Nat} : l ∈ alphabet f ↔ l.1 ∈ f.distinctVars := by
  obtain ⟨v,b⟩ := l
  cases b <;> simp [alphabet,List.mem_flatMap,Prod.mk.injEq,eq_comm]

def cuts (cap : Nat) (q : Query) : CNF Nat :=
  ((plans cap (alphabet q.1)).filter (deficient q)).map denial

theorem cuts_exact {cap : Nat} {q : Query} {r : Clause Nat} : r ∈ cuts cap q ↔
    ∃ pins ∈ plans cap (alphabet q.1),deficient q pins = true ∧ denial pins = r := by
  simp [cuts,List.mem_map,List.mem_filter,and_assoc]

theorem plans_scope {cap : Nat} {ls pins : Pins} (used : pins ∈ plans cap ls) : pins ⊆ ls := by
  induction cap generalizing ls pins with
  | zero =>
    have empty : pins = [] := List.mem_singleton.mp used
    simp [empty]
  | succ k ih =>
    rw [plans,List.mem_cons] at used
    rcases used with rfl | somewhere
    · simp
    · obtain ⟨l,here,below⟩ := List.mem_flatMap.mp somewhere
      obtain ⟨tail,seen,rfl⟩ := List.mem_map.mp below
      have small := ih seen
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact here
      · exact (List.mem_filter.mp (small h)).1

theorem cuts_hold {cap : Nat} {q : Query} {a : Nat → Bool} (matched : Compatible q a) :
    (cuts cap q).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r emitted
  obtain ⟨pins,used,bad,rfl⟩ := cuts_exact.mp emitted
  exact compatible_validates matched (fun l present => alphabet_exact.mp (plans_scope used present)) bad

theorem neighborhood_is_hall_union (q : Query) (a : Nat → Bool) (s : Finset (Active q.1)) :
    (neighborhood q (s.toList.map (fun v => (v.val,a v.val)))).toFinset =
      s.biUnion (fun v => (occurrenceRows q.1 q.2 (v.val,a v.val)).toFinset) := by
  ext i
  simp only [List.mem_toFinset,Finset.mem_biUnion,mem_neighborhood]
  constructor
  · rintro ⟨listed,l,chosen,there⟩
    obtain ⟨v,inside,rfl⟩ := List.mem_map.mp chosen
    exact ⟨v,Finset.mem_toList.mp inside,mem_occurrenceRows.mpr ⟨listed,there⟩⟩
  · rintro ⟨v,inside,offer⟩
    obtain ⟨listed,there⟩ := mem_occurrenceRows.mp offer
    exact ⟨listed,(v.val,a v.val),List.mem_map_of_mem (Finset.mem_toList.mpr inside),there⟩

theorem full_cuts_exact {cap : Nat} {q : Query} (enough : q.1.numVars ≤ cap) {a : Nat → Bool} :
    (cuts cap q).eval a = true ↔ Compatible q a := by
  classical
  refine ⟨fun yes => ?_,cuts_hold⟩
  let available (v : Active q.1) := (occurrenceRows q.1 q.2 (v.val,a v.val)).toFinset
  have hall (s : Finset (Active q.1)) : s.card ≤ (s.biUnion available).card := by
    by_contra small
    let pins := s.toList.map (fun v => (v.val,a v.val))
    have length : pins.length = s.card := by simp [pins]
    have namesEq : names pins = s.toList.map Subtype.val := by simp [pins,names,List.map_map,Function.comp_def]
    have once : (names pins).Nodup := namesEq.symm ▸ s.nodup_toList.map Subtype.val_injective
    have inside : pins ⊆ alphabet q.1 := by
      intro l used
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
      exact alphabet_exact.mpr (List.mem_toFinset.mp v.property)
    have room : pins.length ≤ cap := by
      rw [length]
      apply (Finset.card_le_univ s).trans
      change Fintype.card (↥q.1.distinctVars.toFinset) ≤ cap
      rwa [Fintype.card_coe,List.toFinset_card_of_nodup (CNF.nodup_distinctVars q.1),CNF.length_distinctVars]
    have bad : deficient q pins = true := deficient_exact.mpr ⟨once,by
      rw [neighborhood_is_hall_union,length]
      exact Nat.lt_of_not_ge small⟩
    have checked := (CNF.eval_eq_true_iff ..).mp yes _ (cuts_exact.mpr ⟨pins,plans_complete inside once room,bad,rfl⟩)
    have contradicts : (denial pins).eval a = false := denial_false_iff.mpr (by
      intro l belongs
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp belongs
      rfl)
    rw [contradicts] at checked
    contradiction
  obtain ⟨row,injective,offered⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective available).mp hall
  exact ⟨row,injective,fun v => List.mem_toFinset.mp (offered v)⟩

def augment (cap : Nat) (q : Query) : CNF Nat := q.1 ++ cuts cap q

theorem augment_preserves_compatible {cap : Nat} {q : Query} {a : Nat → Bool}
    (orig : q.1.eval a = true) (matched : Compatible q a) : (augment cap q).eval a = true := by
  simp [augment,CNF.eval_append,orig,cuts_hold (cap := cap) matched]

def rejects (cap : Nat) (q : Query) : Bool := Probe.emptyRow (augment cap q).unitPropagate

theorem rejects_no_compatible {cap : Nat} {q : Query} (bad : rejects cap q = true) :
    ¬ ∃ a : Nat → Bool,q.1.eval a = true ∧ Compatible q a := by
  rintro ⟨a,orig,matched⟩
  have empty := (Probe.emptyRow_iff _).mp bad
  exact (CNF.not_satisfiable_of_nil_mem_unitPropagate empty) ⟨a,augment_preserves_compatible orig matched⟩

def allPositions (f : CNF Nat) : Query := (f,List.range f.length)

theorem global_compatible_of_sat {f : CNF Nat} (sat : f.Satisfiable)
    {m : ChoiceCapacity.Matching (system f)} (maximal : Largest m) (all : m.colors = f.distinctVars.toFinset) :
    ∃ a : Nat → Bool,f.eval a = true ∧ Compatible (allPositions f) a := by
  obtain ⟨pick,valid,used,_⟩ := optimal_reuse maximal sat
  obtain ⟨a,solved,sign⟩ := selection_model valid
  let r := ChoiceCapacity.ofSelection (system f) pick valid.1
  have full : r.colors = f.distinctVars.toFinset := used.trans all
  let color (v : Active f) : {v // v ∈ r.colors} := ⟨v.val,full.symm ▸ v.property⟩
  let owner (v : Active f) := (r.row (color v)).val
  refine ⟨a,solved,owner,?_,fun v => ?_⟩
  · intro x y same
    exact Subtype.ext (congrArg (fun v : {i : Nat // i ∈ r.colors} => v.val) (r.distinct (Fin.ext same)))
  · have eq : (pick (r.row (color v))).1 = v.val := r.correct (color v)
    have literal : (v.val,a v.val) = pick (r.row (color v)) :=
      Prod.ext eq.symm (eq ▸ sign (r.row (color v)))
    refine mem_occurrenceRows.mpr ⟨List.mem_range.mpr (r.row (color v)).isLt,?_⟩
    change (v.val,a v.val) ∈ f.getD ((r.row (color v)).val) []
    rw [literal,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (r.row (color v)).isLt]
    exact valid.1 _

theorem global_augment_exact {f : CNF Nat}
    {m : ChoiceCapacity.Matching (system f)} (maximal : Largest m) (all : m.colors = f.distinctVars.toFinset)
    (cap : Nat) : (augment cap (allPositions f)).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    have main := (Bool.and_eq_true_iff.mp (by simpa only [augment,CNF.eval_append] using yes)).1
    exact ⟨a,main⟩
  · intro sat
    obtain ⟨a,orig,matched⟩ := global_compatible_of_sat sat maximal all
    exact ⟨a,augment_preserves_compatible orig matched⟩

end CanonicalResidual.SignedChoice.HallCuts
