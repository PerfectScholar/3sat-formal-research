import ResidualColourPairChoice
import ResidualColourPairQuotient
import ResidualScopeGuardImplicationTable

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice

open Cslib.Logic.PL
open Erase (Pattern inspect erase)
open PairBoundary (Hue allows)
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build precedes)

def forced (o : Oracle) (v : Nat) (b : Bool) : Bool :=
  precedes o (v,!b) (v,b)

def firstPair (xs : List Nat) : Option Edge :=
  match xs with
  | a :: b :: _ => some (a,b)
  | _ => none

def selected (p : Pattern) (o : Oracle) : List Nat :=
  ((erase p).1.filter fun v => forced o v true).dedup

def sameRest (o : Oracle) (e : Edge) : Bool := forced o e.1 false && forced o e.2 false

def pick (p : Pattern) (o : Oracle) : Option Edge :=
  (firstPair (selected p o)).orElse fun _ => (table p).find? (sameRest o)

def applyTable (p : Pattern) (o : Oracle) : Option (Option Graph) :=
  if o.1 then some none else (pick p o).map fun e => some (PairQuotient.identify p.1 e)

def attempt (q : Graph × Nat) : Option (Option Graph) :=
  let p := inspect q
  if shape p then applyTable p (build (frame p)) else none

def scope (g : Graph) : Graph := induce g g.1

def scan (g : Graph) : Option (Option Graph) :=
  let bounded := scope g
  bounded.1.findSome? fun seed => attempt (bounded,seed)

theorem forced_exact {p : Pattern} {v : Nat} {b : Bool} :
    forced (build (frame p)) v b = true ↔
      ∀ z : Nat → Bool, (frame p).eval z = true → z v = b := by
  rw [forced,GuardImplicationTable.precedes_exact (frame_width p),GuardAnchorOrder.Precedes]
  constructor
  · intro h z sat
    by_cases good : z v = b
    · exact good
    · have other : z v = !b := by cases b <;> cases value : z v <;> simp_all
      exact beq_iff_eq.mp (h z sat (beq_iff_eq.mpr other))
  · intro h z sat _
    exact beq_iff_eq.mpr (h z sat)

theorem first_pair_mem {xs : List Nat} {e : Edge} (distinct : xs.Nodup)
    (found : firstPair xs = some e) : e.1 ∈ xs ∧ e.2 ∈ xs ∧ e.1 ≠ e.2 := by
  cases xs with
  | nil => contradiction
  | cons a rest =>
    cases rest with
    | nil => contradiction
    | cons b tail =>
      obtain rfl := Option.some.inj found
      have apart : a ≠ b := fun eq =>
        (List.nodup_cons.mp distinct).1 (List.mem_cons.mpr (.inl eq))
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self,apart⟩

theorem picked_sound {p : Pattern} {e : Edge} (picked : pick p (build (frame p)) = some e) :
    e.1 ∈ (erase p).1 ∧ e.2 ∈ (erase p).1 ∧ e.1 ≠ e.2 ∧
    ∀ (f : Nat → Hue) (h : Hue), Proper (erase p) f →
      (∀ r ∈ table p,allows f r h) → f e.1 = f e.2 := by
  let o := build (frame p)
  cases scan : firstPair (selected p o) with
  | some a =>
    have eq : a = e := by simpa [pick,o,scan] using picked
    subst e
    obtain ⟨hx,hy,apart⟩ := first_pair_mem (List.nodup_dedup _) scan
    obtain ⟨left,fx⟩ := List.mem_filter.mp (List.mem_dedup.mp hx)
    obtain ⟨right,fy⟩ := List.mem_filter.mp (List.mem_dedup.mp hy)
    refine ⟨left,right,apart,fun f h proper works => ?_⟩
    have sat := model_frame proper works
    exact (of_decide_eq_true ((forced_exact.mp fx) _ sat) : f a.1 = h).trans
      (of_decide_eq_true ((forced_exact.mp fy) _ sat) : f a.2 = h).symm
  | none =>
    have found : (table p).find? (sameRest o) = some e := by simpa [pick,o,scan] using picked
    have used := List.mem_of_find?_eq_some found
    have checks : sameRest o e = true := List.find?_some found
    have test := Bool.and_eq_true_iff.mp checks
    obtain ⟨left,right⟩ := table_names used
    refine ⟨left,right,Nat.ne_of_lt (table_ordered used),fun f h proper works => ?_⟩
    have sat := model_frame proper works
    rcases works e used with same | first | last
    · exact same
    · exact (of_decide_eq_false ((forced_exact.mp test.1) _ sat) first.symm).elim
    · exact (of_decide_eq_false ((forced_exact.mp test.2) _ sat) last.symm).elim

theorem attempt_exact {g : Graph} {seed : Nat} {out : Option Graph}
    (scoping : PairQuotient.ScopedEdges g) (live : seed ∈ g.1) (found : attempt (g,seed) = some out) :
    PairQuotient.Feasible out ↔ Colourable g 3 := by
  let p := inspect (g,seed)
  change (if shape p then applyTable p (build (frame p)) else none) = some out at found
  cases shapeH : shape p with
  | false => simp [shapeH] at found
  | true =>
    rw [shapeH,ite_eq_left rfl,applyTable] at found
    split at found
    · rename_i clash
      have bad : ¬ (frame p).Satisfiable := (GuardImplicationTable.conflict_exact (frame_width p)).mp clash
      have fail : ¬ Colourable g 3 := fun yes => by
        obtain ⟨z,_,sat,_⟩ := (boundary_exact live shapeH).mp yes
        exact bad ⟨z,sat⟩
      obtain rfl := Option.some.inj found
      exact iff_of_false (by simp [PairQuotient.Feasible]) fail
    · cases wanted : pick p (build (frame p)) with
      | none => simp [wanted] at found
      | some edge =>
        simp only [wanted,Option.map_some,Option.some.injEq] at found
        subst out
        obtain ⟨left,_,apart,forcedEqual⟩ := picked_sound wanted
        change Colourable (PairQuotient.identify g edge) 3 ↔ Colourable g 3
        refine (PairQuotient.identify_exact scoping (Erase.erase_mem.mp left).1 apart 3).trans ?_
        constructor
        · exact fun ⟨f,okay,_⟩ => ⟨f,okay⟩
        · rintro ⟨f,okay⟩
          obtain ⟨proper,h,works⟩ := (models_exact live shapeH f).mp ⟨f,okay,fun _ _ => rfl⟩
          exact ⟨f,okay,forcedEqual f h proper works⟩

theorem attempt_shrinks {g out : Graph} {seed : Nat} (found : attempt (g,seed) = some (some out)) :
    out.1.length < g.1.length := by
  let p := inspect (g,seed)
  change (if shape p then applyTable p (build (frame p)) else none) = some (some out) at found
  cases h : shape p with
  | false => simp [h] at found
  | true =>
    rw [h,ite_eq_left rfl,applyTable] at found
    split at found
    · simp at found
    · cases picked : pick p (build (frame p)) with
      | none => simp [picked] at found
      | some e =>
        simp only [picked,Option.map_some,Option.some.injEq] at found
        subst out
        have live : e.2 ∈ g.1 := (Erase.erase_mem.mp (picked_sound picked).2.1).1
        apply List.length_filter_lt_length_iff_exists.mpr
        exact ⟨e.2,live,by simp⟩

theorem scope_scoped (g : Graph) : PairQuotient.ScopedEdges (scope g) := by
  intro e used
  have both := Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2
  exact both.imp List.contains_iff_mem.mp List.contains_iff_mem.mp

theorem scope_exact (g : Graph) : Colourable (scope g) 3 ↔ Colourable g 3 := by
  apply exists_congr
  intro f
  constructor
  · intro proper a ha b hb hit
    have edge := (induced_adjacent (g := g) ha hb).trans hit
    exact proper a ha b hb edge
  · intro proper a ha b hb hit
    have edge := (induced_adjacent (g := g) ha hb).symm.trans hit
    exact proper a ha b hb edge

theorem scan_exact {g : Graph} {out : Option Graph} (found : scan g = some out) :
    PairQuotient.Feasible out ↔ Colourable g 3 := by
  obtain ⟨seed,live,hit⟩ := List.exists_of_findSome?_eq_some found
  exact (attempt_exact (scope_scoped _) live hit).trans (scope_exact g)

theorem scan_shrinks {g out : Graph} (found : scan g = some (some out)) : out.1.length < g.1.length := by
  obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some found
  exact attempt_shrinks (g := scope g) hit

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice
