import ResidualIncidenceComponentFrames
import ResidualIncidenceSharedPivotExample

/-! The separate frames need two branches each, even when simultaneous branching exceeds its cap. -/
namespace CanonicalResidual.FourCube.ComponentFrames.Examples

open Cslib.Logic.PL ProjectionWidth
open BoundaryStates (Fits MajorityClosed majority)
open SharedPivot.Examples (binaryFamily binaryFamily_width positive_family_exact)

private def first (sign : Bool) : Clause Nat := [(0,sign),(1,true),(3,true)]

private def node (i j : Nat) : Nat := 9+3*i+j

private def owner (v : Nat) : Nat := if v < 9 then 0 else 1+(v-9)/3

private theorem owner_node (i j : Nat) (hj : j < 3) : owner (node i j) = i+1 := by
  unfold owner node
  split <;> omega

private def extra (i : Nat) : Clause Nat := [(node i 0,true),(node i 1,true),(node i 2,true)]

private def shortened (i : Nat) : Clause Nat := [(node i 0,true),(node i 2,true)]

private def binaryPart (i : Nat) : CNF Nat :=
  [[(node i 0,false),(node i 1,true)],[(node i 0,true),(node i 1,false)],
    [(node i 0,false),(node i 2,true)]]

private def extras (n : Nat) : CNF Nat := (List.range n).map extra

private def sharedRows (n : Nat) : CNF Nat := (List.range n).flatMap binaryPart

private def base (sign : Bool) : Guarded.Query := SharedPivot.Examples.family 0 sign

def family (n : Nat) (sign : Bool) : Guarded.Query :=
  ((base sign).1 ++ sharedRows n,(first sign :: extras n),(base sign).2.2)

private def guard (sign : Bool) : Nat → Clause Nat
  | 0 => first sign
  | i+1 => extra i

private theorem guard_list (n : Nat) (sign : Bool) : (family n sign).2.1 =
    (List.range (n+1)).map (guard sign) := by
  simp [List.range_succ_eq_map,family,extras,guard,List.map_map,Function.comp_def]

private theorem owner_first {sign : Bool} {l : Literal Nat} (hl : l ∈ first sign) : owner l.1 = 0 := by
  simp [first] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

private theorem owner_extra {i : Nat} {l : Literal Nat} (hl : l ∈ extra i) : owner l.1 = i+1 := by
  simp [extra] at hl
  rcases hl with rfl | rfl | rfl <;> exact owner_node _ _ (by decide)

private theorem owner_guard {i : Nat} {sign : Bool} {l : Literal Nat} (hl : l ∈ guard sign i) : owner l.1 = i := by
  cases i
  · exact owner_first hl
  · exact owner_extra hl

private theorem guard_nonempty (sign : Bool) (i : Nat) : guard sign i ≠ [] := by
  cases i <;> simp [guard,first,extra]

private theorem guard_width (sign : Bool) (i : Nat) : (guard sign i).length = 3 := by
  cases i <;> simp [guard,first,extra]

private theorem owner_binary {i : Nat} {r : Clause Nat} (hr : r ∈ binaryPart i)
    {l : Literal Nat} (hl : l ∈ r) : owner l.1 = i+1 := by
  simp [binaryPart] at hr
  rcases hr with rfl | rfl | rfl <;> simp at hl <;>
    rcases hl with rfl | rfl <;> exact owner_node _ _ (by decide)

private theorem owner_row (n : Nat) (sign : Bool) (r : Clause Nat) (hr : r ∈ Component.union (frame (family n sign)))
    (l m : Literal Nat) (hl : l ∈ r) (hm : m ∈ r) : owner l.1 = owner m.1 := by
  rcases List.mem_append.mp hr with thin | wide
  · rcases List.mem_append.mp thin with core | rest
    · have eq : r = [(0,true),(2,true)] := List.mem_singleton.mp core
      subst r
      simp at hl hm
      rcases hl with rfl | rfl <;> rcases hm with rfl | rfl <;> decide
    · obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp rest
      exact (owner_binary hr hl).trans (owner_binary hr hm).symm
  · change r ∈ (family n sign).2.1 at wide
    rw [guard_list] at wide
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp wide
    exact (owner_guard hl).trans (owner_guard hm).symm

private theorem zone_owner {f : CNF Nat} (closed : ∀ r ∈ f,∀ l m : Literal Nat,l ∈ r → m ∈ r → owner l.1 = owner m.1)
    {u v : Nat} (inside : v ∈ Component.zone f (Component.links f) u) : owner u = owner v := by
  let a (w : Nat) := decide (owner w = owner u)
  have good : (Component.links f).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp hc
    cases r with
    | nil => simp [Component.rowLinks] at used
    | cons head rest =>
      obtain ⟨l,hl,part⟩ := List.mem_flatMap.mp used
      have eq := closed (head::rest) hr head l List.mem_cons_self (List.mem_cons_of_mem _ hl)
      have rowOK := (Component.equalityRows_eval head.1 l.1 a).mpr (by simp [a,eq])
      exact (CNF.eval_eq_true_iff ..).mp rowOK c part
  have same := (Component.zone_mem.mp inside).2 a good
  simpa [a,eq_comm] using same

private theorem wide_unique (n : Nat) (sign : Bool) : (family n sign).2.1.Nodup := by
  rw [guard_list]
  apply List.Nodup.map _ List.nodup_range
  intro i j eq
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (guard_nonempty sign i)
  exact (owner_guard hl).symm.trans (owner_guard (eq ▸ hl))

private theorem one_wide_of_parts {n : Nat} {sign : Bool} {u : Unate.Phases} (hu : u ∈ parts (family n sign)) :
    u.2.length ≤ 1 := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hu
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  let p := frame (family n sign)
  let z := Component.zone (Component.union p) (Component.links (Component.union p)) v
  let f := TwoTerminal.localRows p.2 z
  have unique : f.Nodup := (List.filter_sublist).nodup (wide_unique n sign)
  have same (r : Clause Nat) (hr : r ∈ f) : r = guard sign (owner v) := by
    obtain ⟨source,l,hl,connected⟩ := TwoTerminal.mem_local.mp hr
    change r ∈ (family n sign).2.1 at source
    rw [guard_list] at source
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp source
    have idx := (owner_guard hl).symm.trans (zone_owner (owner_row n sign) connected).symm
    rw [idx]
  change f.length ≤ 1
  cases h : f with
  | nil => simp
  | cons r rest =>
    cases rest with
    | nil => simp
    | cons t tail =>
      have hr := same r (by simp [h])
      have ht := same t (by simp [h])
      rw [h,hr,ht] at unique
      simp at unique

private theorem one_room (u : Unate.Phases) (count : u.2.length ≤ 1) (width : ∀ r ∈ u.2,r.length ≤ 3)
    (nz : ∀ r ∈ u.2,r ≠ []) : PackedCover.room (localInput u) = true := by
  cases h : u.2 with
  | nil =>
    apply PackedCover.room_of_small_transversal (q := localQuery u) width (∅ : Finset Nat)
    · simp [localQuery,h]
    · simp [localQuery,h]
  | cons r rs =>
    have tail : rs = [] := List.length_eq_zero_iff.mp (by simpa [h] using count)
    have pair : u.2 = [r] := by simpa [tail] using h
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ (nz r (by simp [pair]))
    apply PackedCover.room_of_small_transversal (q := localQuery u) width ({l.1} : Finset Nat)
    · intro t ht
      have eq : t = r := by simpa [localQuery,pair] using ht
      subst t
      exact ⟨l,hl,Finset.mem_singleton_self l.1⟩
    · simp [localQuery,pair]

set_option maxHeartbeats 1300000 in
theorem family_ready (n : Nat) (sign : Bool) : ready (family n sign,parts (family n sign)) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply (Context.widthCheck_exact _).mpr
    intro r hr
    rcases List.mem_append.mp hr with core | tail
    · have eq : r = [(0,true),(2,true)] := List.mem_singleton.mp core
      subst r
      decide
    · obtain ⟨i,_,use⟩ := List.mem_flatMap.mp tail
      simp [binaryPart] at use
      rcases use with rfl | rfl | rfl <;> simp
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro r hr
      rw [guard_list] at hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      simp [guard_width]
    · apply List.all_eq_true.mpr
      intro u hu
      have one := one_wide_of_parts hu
      obtain ⟨s,_,rfl⟩ := List.mem_map.mp hu
      refine one_room _ one ?_ ?_
      · intro r seen
        have h := (TwoTerminal.mem_local.mp seen).1
        change r ∈ (family n sign).2.1 at h
        rw [guard_list] at h
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
        simp [guard_width]
      · intro r seen h
        obtain ⟨_,l,hl,_⟩ := TwoTerminal.mem_local.mp seen
        exact List.not_mem_nil (h ▸ hl)

private theorem shorten_exact (i : Nat) (a : Nat → Bool) (good : (binaryPart i).eval a = true) :
    (extra i).eval a = (shortened i).eval a := by
  have same : a (node i 0) = a (node i 1) := by
    cases h0 : a (node i 0) <;> cases h1 : a (node i 1) <;>
      simp [binaryPart,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h1] at good ⊢
  simp [extra,shortened,Clause.eval_cons,Literal.eval,← same]

private theorem extras_short (n : Nat) (a : Nat → Bool) (good : (sharedRows n).eval a = true) :
    (extras n).eval a = CNF.eval a ((List.range n).map shortened) := by
  have each (i : Nat) (hi : i ∈ List.range n) : (extra i).eval a = (shortened i).eval a := by
    apply shorten_exact
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp good r (List.mem_flatMap.mpr ⟨i,hi,hr⟩)
  apply Bool.eq_iff_iff.mpr
  simp only [extras,CNF.eval_eq_true_iff,List.forall_mem_map]
  exact ⟨fun h i hi => (each i hi).symm.trans (h i hi),fun h i hi => (each i hi).trans (h i hi)⟩

def formula (n : Nat) : CNF Nat := (binaryFamily 0 ++ sharedRows n) ++ (List.range n).map shortened

private theorem formula_width (n : Nat) : Context.Binary (formula n) := by
  intro r hr
  rcases List.mem_append.mp hr with before | after
  · rcases List.mem_append.mp before with core | fromBlock
    · exact binaryFamily_width 0 r core
    · obtain ⟨i,_,used⟩ := List.mem_flatMap.mp fromBlock
      simp [binaryPart] at used
      rcases used with rfl | rfl | rfl <;> simp
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp after
    simp [shortened]

theorem positive_exact (n : Nat) (a : Nat → Bool) :
    Guarded.Holds (family n true) a ↔ (formula n).eval a = true := by
  simp only [family,Guarded.Holds,formula,CNF.eval_append,CNF.eval_cons,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨core,rows⟩,⟨firstGood,rest⟩,models⟩
    have headGood : CNF.eval a (base true).2.1 = true := by
      change CNF.eval a [first true] = true
      simp [CNF.eval_cons,firstGood]
    exact ⟨⟨(positive_family_exact 0 a).mp ⟨core,headGood,models⟩,rows⟩,
      (extras_short n a rows).symm.trans rest⟩
  · rintro ⟨⟨core,rows⟩,tail⟩
    obtain ⟨coreGood,head,models⟩ := (positive_family_exact 0 a).mpr core
    have firstGood : (first true).eval a = true :=
      (CNF.eval_eq_true_iff ..).mp head (first true) List.mem_cons_self
    exact ⟨⟨coreGood,rows⟩,⟨firstGood,(extras_short n a rows).trans tail⟩,models⟩

theorem family_compiled (n : Nat) : ∃ g,synth (family n true) = some g := by
  apply synth_of_majority (family_ready n true)
  intro a b c ha hb hc
  exact (positive_exact n _).mpr (BinaryCoreSummary.widthTwo_majority _ (formula_width n) a b c
    ((positive_exact n _).mp ha) ((positive_exact n _).mp hb) ((positive_exact n _).mp hc))

theorem family_local_frame_bound {n : Nat} {sign : Bool} {u : Unate.Phases}
    (listed : u ∈ parts (family n sign)) : (table u).2.length ≤ 27 := by
  have per := ready_local (family_ready n sign) u listed
  have count := one_wide_of_parts listed
  exact (table_within per.2).trans (Nat.pow_le_pow_left (show u.2.length+2 ≤ 3 by omega) 3)

theorem global_over_budget : PackedCover.room
    (family 11 true,PackedCover.transversal (family 11 true).2.1) = false ∧
    (PackedCover.transversal (family 11 true).2.1).length = 12 := by
  decide +kernel

theorem global_branch_count :
    2^(PackedCover.transversal (family 11 true).2.1).length = 4096 ∧
      PackedCover.budget (family 11 true).2.1 = 2744 := by
  rw [global_over_budget.2]
  decide

private def rawPart (x y : Bool) (t : Clause Nat) : CNF Nat := t.map fun l => [(4,!x),(5,!y),l]

private def raw (n : Nat) (sign : Bool) : CNF Nat :=
  let p := family n sign
  let t := p.2.2
  rawPart false false t.1 ++ rawPart false true t.2.1 ++
    rawPart true false t.2.2.1 ++ rawPart true true t.2.2.2 ++ p.1 ++ p.2.1

theorem raw_extracts (sign : Bool) : IncidenceGuarded.query (raw 11 sign,4,5) = family 11 sign := by
  cases sign <;> rfl

private theorem raw_ready : IncidenceSaturated.ready (raw 11 true,4,5) = true := by decide +kernel

theorem raw_former_declines : IncidencePackedCover.compile (raw 11 true,4,5) = none := by
  simp [IncidencePackedCover.compile,raw_ready,raw_extracts,PackedCover.synth,PackedCover.attempt,global_over_budget.1]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem only_two_name_zone : (IncidenceAutarky.zones (raw 11 true)).filter
    (fun ns => ns.length == 2) = [[4,5]] := by
  decide +kernel

theorem raw_former_binary_declines : IncidencePackedCover.binary (raw 11 true) = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro ns listed
  by_cases pair : ns.length = 2
  · have found : ns ∈ (IncidenceAutarky.zones (raw 11 true)).filter (fun ns => ns.length == 2) :=
      List.mem_filter.mpr ⟨listed,by simpa only [beq_iff_eq] using pair⟩
    have eq := List.mem_singleton.mp (only_two_name_zone ▸ found)
    subst ns
    simp [IncidencePackedCover.entry,raw_former_declines]
  · simp [IncidencePackedCover.entry,pair]

theorem raw_recovers : IncidenceComponentFrames.binary (raw 11 true) = some true := by
  obtain ⟨g,compiled⟩ := family_compiled 11
  have reduced : IncidenceComponentFrames.compile (raw 11 true,4,5) =
      some (IncidenceGuarded.fix (raw 11 true,4,5) g) := by
    simp [IncidenceComponentFrames.compile,raw_ready,raw_extracts,compiled]
  have zone : [4,5] ∈ IncidenceAutarky.zones (raw 11 true) := by decide +kernel
  have worked : IncidenceComponentFrames.entry (raw 11 true,[4,5]) =
      some (Cslib.Complexity.TwoSAT.solve (IncidenceGuarded.fix (raw 11 true,4,5) g)) := by
    change (IncidenceComponentFrames.compile (raw 11 true,4,5)).map Cslib.Complexity.TwoSAT.solve = _
    rw [reduced]
    rfl
  let a (v : Nat) := decide (9 ≤ v) || ([0,1,4] : List Nat).contains v
  have sat : (raw 11 true).Satisfiable := ⟨a,by decide +kernel⟩
  have result := (IncidenceComponentFrames.entry_exact (p := (raw 11 true,[4,5])) worked).mpr sat
  exact IncidenceComponentFrames.binary_of_entry zone (by simpa only [result] using worked)

theorem raw_staged : IncidenceComponentFrames.probe 1 (raw 11 true) = some true :=
  IncidenceComponentFrames.probe_of_binary raw_recovers

private def high (bits : List Nat) (v : Nat) : Bool := decide (9 ≤ v) || bits.contains v

private def holdsTest (q : Guarded.Query) (a : Nat → Bool) : Bool :=
  q.1.eval a && q.2.1.eval a && (terms q.2.2).any (fun t => t.all (Literal.eval a))

private theorem holdsTest_iff (q : Guarded.Query) (a : Nat → Bool) :
    holdsTest q a = true ↔ Guarded.Holds q a := by
  have test (t : Clause Nat) : t.all (Literal.eval a) = true ↔ Fits a t := by
    simp [Fits,List.all_eq_true,Literal.eval_eq_true_iff]
  simp only [holdsTest,Guarded.Holds,Models,Bool.and_eq_true,List.any_eq_true,test,and_assoc]

private theorem flipped_not_majority : ¬ MajorityClosed (Guarded.Holds (family 11 false)) := by
  intro closed
  let a := high [0,1]
  let b := high [2]
  let c := high [0,3]
  have found := closed a b c ((holdsTest_iff ..).mp (by decide +kernel))
    ((holdsTest_iff ..).mp (by decide +kernel)) ((holdsTest_iff ..).mp (by decide +kernel))
  have wrong : holdsTest (family 11 false) (fun v => majority (a v) (b v) (c v)) = false := by
    decide +kernel
  exact Bool.false_ne_true (wrong.symm.trans ((holdsTest_iff ..).mpr found))

theorem flipped_declines : synth (family 11 false) = none := by
  cases h : synth (family 11 false) with
  | none => rfl
  | some g =>
    obtain ⟨thin,meaning⟩ := synth_exact h
    apply (flipped_not_majority ?_).elim
    intro a b c ha hb hc
    exact (meaning _).mp (BinaryCoreSummary.widthTwo_majority _ thin a b c
      ((meaning _).mpr ha) ((meaning _).mpr hb) ((meaning _).mpr hc))

theorem flipped_no_binary (g : CNF Nat) (thin : Context.Binary g) :
    ¬ ∀ a,GuardedCoreProjection.Projects g (Guarded.scope (family 11 false)) a ↔ Guarded.Holds (family 11 false) a :=
  decline_no_binary (family_ready 11 false) flipped_declines g thin

private def crossed : Guarded.Query :=
  ([[(0,false)],[(1,false)]],[], ([(0,true)],[(1,true)],[(0,true)],[(1,true)]))

theorem independent_phase_choices_fail :
    ((prepare (crossed,parts crossed)).2.2.2.all fun t =>
      (terms crossed.2.2).any (fun u => localCheck t u)) = true ∧
    checked (prepare (crossed,parts crossed),[]) = true := by
  decide +kernel

theorem crossed_unsat : ¬ ∃ a,Guarded.Holds crossed a := by
  rintro ⟨a,ha⟩
  have ok : ready (crossed,parts crossed) = true := by decide +kernel
  have empty := (checked_exact ok []).mp independent_phase_choices_fail.2 a ha
  simp at empty

end CanonicalResidual.FourCube.ComponentFrames.Examples
