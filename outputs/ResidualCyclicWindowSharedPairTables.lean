import ResidualPairThreeBoundaryProfile
import BinaryCoreBarrier
import ResidualTwoTerminalProjection

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.SharedPairTables

open Cslib.Logic.PL
open BoundaryStates (Fits PairTests MajorityClosed majority extendFromPairTests)
open ProjectionWidth.RelativeBorder (Border Phase Distinct WidthTwo phaseOf evalTable evalTable_eq
  mem_candidates hull hull_width hull_keeps)
open PairProjection.ThreeBoundary (assignment assignment_phase compile_eval uncovered)

set_option maxHeartbeats 6500000

abbrev Ends := Nat × Nat
abbrev Factor := Nat × List Phase
abbrev Bank := List Factor

def border (p : Ends) (w : Nat) : Border := (p.1,p.2,w)

def models (p : Ends) (b : Bank) (a : Nat → Bool) : Prop :=
  ∀ t ∈ b,phaseOf (border p t.1) a ∈ t.2

def valid (p : Ends) (b : Bank) : Prop :=
  p.1 ≠ p.2 ∧ (b.map Prod.fst).Nodup ∧ ∀ t ∈ b,t.1 ≠ p.1 ∧ t.1 ≠ p.2

def livePairs (b : Bank) : List (Bool × Bool) :=
  TwoTerminal.bits.filter fun s => b.all fun t => t.2.contains (s.1,s.2,false) || t.2.contains (s.1,s.2,true)

def trim (live : List (Bool × Bool)) (pos : List Phase) : List Phase :=
  pos.filter fun s => live.contains (s.1,s.2.1)

theorem live_iff {b : Bank} {h : Bool × Bool} :
    h ∈ livePairs b ↔ ∀ t ∈ b, ∃ c, (h.1,h.2,c) ∈ t.2 := by
  rcases h with ⟨x,y⟩
  simp only [livePairs,List.mem_filter,TwoTerminal.bits_complete,true_and,List.all_eq_true,
    Bool.or_eq_true,List.contains_iff_mem,Bool.exists_bool]

theorem models_live {p : Ends} {b : Bank} {a : Nat → Bool} (sat : models p b a) :
    (a p.1,a p.2) ∈ livePairs b :=
  live_iff.mpr fun t ht => ⟨a t.1,sat t ht⟩

theorem trim_iff {b : Bank} {t : Factor} {s : Phase} :
    s ∈ trim (livePairs b) t.2 ↔ s ∈ t.2 ∧ (s.1,s.2.1) ∈ livePairs b := by
  simp [trim]

theorem trim_preserves (p : Ends) (b : Bank) (a : Nat → Bool) :
    (∀ t ∈ b,phaseOf (border p t.1) a ∈ trim (livePairs b) t.2) ↔ models p b a :=
  ⟨fun h t ht => (trim_iff.mp (h t ht)).1,fun h t ht => trim_iff.mpr ⟨h t ht,models_live h⟩⟩

private theorem read_distinct {p : Ends} {b : Bank} (good : valid p b) {t : Factor} (ht : t ∈ b) :
    Distinct (border p t.1) :=
  ⟨good.1,(good.2.2 t ht).1.symm,(good.2.2 t ht).2.symm⟩

theorem trim_projects {p : Ends} {b : Bank} (good : valid p b) {t : Factor} (ht : t ∈ b)
    (a : Nat → Bool) :
    phaseOf (border p t.1) a ∈ trim (livePairs b) t.2 ↔
      ∃ c : Nat → Bool,models p b c ∧
        ∀ v ∈ ProjectionWidth.RelativeBorder.names (border p t.1),c v = a v := by
  classical
  constructor
  · intro accept
    obtain ⟨here,common⟩ := trim_iff.mp accept
    have choices (w : Nat) (h : ∃ e ∈ b,e.1=w) :
        ∃ bit, ∀ e ∈ b,e.1=w → (a p.1,a p.2,bit) ∈ e.2 := by
      obtain ⟨e,he,rfl⟩ := h
      obtain ⟨bit,works⟩ := live_iff.mp common e he
      refine ⟨bit,fun d hd same => ?_⟩
      have uniq := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst good.2.1)).mp good.2.1
      rw [uniq d hd e he same]
      exact works
    let c (v : Nat) :=
      if v = p.1 ∨ v = p.2 ∨ v = t.1 then a v
      else if h : ∃ e ∈ b,e.1=v then (choices v h).choose else a v
    have left : c p.1 = a p.1 := by simp [c]
    have right : c p.2 = a p.2 := by simp [c]
    have chosen : c t.1 = a t.1 := by simp [c]
    refine ⟨c,?_,?_⟩
    · intro e he
      change (c p.1,c p.2,c e.1) ∈ e.2
      rw [left,right]
      by_cases same : e.1 = t.1
      · have uniq := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst good.2.1)).mp good.2.1
        rw [uniq e he t ht same,chosen]
        exact here
      · have present : ∃ k ∈ b,k.1=e.1 := ⟨e,he,rfl⟩
        have bit : c e.1 = (choices e.1 present).choose := by
          have off : ¬(e.1 = p.1 ∨ e.1 = p.2 ∨ e.1 = t.1) := by
            simp [(good.2.2 e he).1,(good.2.2 e he).2,same]
          simp only [c,ite_eq_right off,dite_eq_left present]
        rw [bit]
        exact (choices e.1 present).choose_spec e he rfl
    · intro v hv
      simp only [ProjectionWidth.RelativeBorder.names,border,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact left
      · exact right
      · exact chosen
  · rintro ⟨c,sat,agrees⟩
    have same : phaseOf (border p t.1) c = phaseOf (border p t.1) a := by
      simp only [phaseOf,border,agrees p.1 (by simp [ProjectionWidth.RelativeBorder.names,border]),
        agrees p.2 (by simp [ProjectionWidth.RelativeBorder.names,border]),
        agrees t.1 (by simp [ProjectionWidth.RelativeBorder.names,border])]
    exact same ▸ (trim_preserves p b c).mpr sat t ht

def check (p : Ends) (b : Bank) : Bool :=
  let live := livePairs b
  b.all fun t => (uncovered (border p t.1) (trim live t.2)).isEmpty

def emit (p : Ends) (b : Bank) : CNF Nat :=
  let live := livePairs b
  b.flatMap fun t => hull (border p t.1) (trim live t.2)

theorem emit_width (p : Ends) (b : Bank) : ∀ r ∈ emit p b,r.length ≤ 2 := by
  intro r hr
  obtain ⟨t,_,used⟩ := List.mem_flatMap.mp hr
  exact (hull_width _ _ _ used).1

theorem emit_exact {p : Ends} {b : Bank} (checked : check p b = true) (a : Nat → Bool) :
    (emit p b).eval a = true ↔ models p b a := by
  unfold emit
  rw [CNF.eval_flatMap_eq_true_iff,← trim_preserves p b a]
  apply forall₂_congr
  intro t ht
  have gone := List.isEmpty_iff.mp (List.all_eq_true.mp checked t ht)
  simpa only [PairProjection.ThreeBoundary.compile,gone,List.map_nil,List.append_nil] using
    compile_eval (border p t.1) (trim (livePairs b) t.2) a

private theorem no_missing_of_majority {e : Border} {pos : List Phase} (unique : Distinct e)
    (closed : MajorityClosed (fun a => phaseOf e a ∈ pos)) : uncovered e pos = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro s hidden
  obtain ⟨notThere,accepts⟩ := PairProjection.ThreeBoundary.mem_uncovered.mp hidden
  let a := assignment e s
  have state : phaseOf e a = s := assignment_phase unique s
  let pins : List (Literal Nat) := (ProjectionWidth.RelativeBorder.names e).map fun v => (v,a v)
  have info {l : Literal Nat} (used : l ∈ pins) : l.1 ∈ ProjectionWidth.RelativeBorder.names e ∧ a l.1 = l.2 := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
    exact ⟨hv,rfl⟩
  have tests : PairTests (fun b => phaseOf e b ∈ pos) pins := by
    intro q small inside
    by_contra impossible
    let row : Clause Nat := q.map Std.Sat.Literal.negate
    have scope (l : Literal Nat) (hl : l ∈ row) : l.1 ∈ ProjectionWidth.RelativeBorder.names e := by
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl
      exact (info (inside _ hm)).1
    have guard (b : Nat → Bool) : row.eval b = false ↔ Fits b q := by
      simp only [row,Clause.eval_eq_false_iff,Fits,List.forall_mem_map]
      refine forall_congr' fun l => forall_congr' fun _ => ?_
      change b l.1 = !(!l.2) ↔ b l.1 = l.2
      rw [Bool.not_not]
    have fits : WidthTwo e [row] := fun r hr => by
      obtain rfl := List.mem_singleton.mp hr
      exact ⟨by simpa [row] using small,scope⟩
    have includes : row ∈ hull e pos := by
      refine List.mem_filter.mpr ⟨mem_candidates.mpr (fits row (by simp)),List.all_eq_true.mpr ?_⟩
      intro t ht
      have phase := assignment_phase unique t
      have acceptsRow : row.eval (assignment e t) = true := by
        apply Bool.eq_true_of_not_eq_false
        intro off
        have there : phaseOf e (assignment e t) ∈ pos := by rwa [phase]
        exact impossible ⟨assignment e t,there,(guard _).mp off⟩
      have observed : evalTable e t [row] = true := by
        rw [← phase,evalTable_eq fits]
        simpa [CNF.eval_cons] using acceptsRow
      exact List.all_eq_true.mp observed row (by simp)
    have passes : (hull e pos).eval a = true := by
      rw [← evalTable_eq (hull_width e pos) a,state]
      exact accepts
    have fails := (guard a).mpr (fun l hl => (info (inside l hl)).2)
    exact Bool.false_ne_true (fails.symm.trans ((CNF.eval_eq_true_iff ..).mp passes row includes))
  obtain ⟨b,ok,agrees⟩ := extendFromPairTests _ closed pins tests
  have same : phaseOf e b = phaseOf e a := by
    have h (v : Nat) (hv : v ∈ ProjectionWidth.RelativeBorder.names e) : b v = a v :=
      agrees (v,a v) (List.mem_map.mpr ⟨v,hv,rfl⟩)
    simp only [phaseOf,h e.1 (by simp [ProjectionWidth.RelativeBorder.names]),
      h e.2.1 (by simp [ProjectionWidth.RelativeBorder.names]),h e.2.2 (by simp [ProjectionWidth.RelativeBorder.names])]
  exact notThere (state ▸ (same ▸ ok))

theorem check_iff_majority {p : Ends} {b : Bank} (good : valid p b) :
    check p b = true ↔ MajorityClosed (models p b) := by
  constructor
  · intro pass a c d ha hc hd
    exact (emit_exact pass _).mp (BinaryCoreSummary.widthTwo_majority _ (emit_width p b) a c d
      ((emit_exact pass a).mpr ha) ((emit_exact pass c).mpr hc) ((emit_exact pass d).mpr hd))
  · intro closed
    apply List.all_eq_true.mpr
    intro t ht
    apply List.isEmpty_iff.mpr
    apply no_missing_of_majority (read_distinct good ht)
    intro a c d ha hc hd
    obtain ⟨x,hx,ax⟩ := (trim_projects good ht a).mp ha
    obtain ⟨y,hy,cy⟩ := (trim_projects good ht c).mp hc
    obtain ⟨z,hz,dz⟩ := (trim_projects good ht d).mp hd
    exact (trim_projects good ht _).mpr ⟨_,closed x y z hx hy hz,fun v hv => by
      rw [ax v hv,cy v hv,dz v hv]⟩

theorem check_iff_binary {p : Ends} {b : Bank} (good : valid p b) :
    check p b = true ↔
      ∃ f : CNF Nat,(∀ r ∈ f,r.length ≤ 2) ∧ ∀ a,f.eval a = true ↔ models p b a := by
  constructor
  · intro ok
    exact ⟨emit p b,emit_width p b,emit_exact ok⟩
  · rintro ⟨f,width,exactly⟩
    apply (check_iff_majority good).mpr
    intro a c d ha hc hd
    exact (exactly _).mp (BinaryCoreSummary.widthTwo_majority f width a c d
      ((exactly a).mpr ha) ((exactly c).mpr hc) ((exactly d).mpr hd))

#print axioms trim_projects
#print axioms emit_exact
#print axioms check_iff_majority
#print axioms check_iff_binary

end CanonicalResidual.SettledCutBarriers.CyclicWindow.SharedPairTables
