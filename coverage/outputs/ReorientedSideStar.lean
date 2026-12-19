import SideProjectionStarNative

/-! Choose the center in the original list, move it first, and orient
negative pairs from it. The existing star recognizer makes the final check. -/
namespace CanonicalResidual.Coverage.ReorientedSideStar

open Cslib.Logic.PL
open ProjectionWidth.ChoiceBipartite

set_option maxRecDepth 5000
set_option maxHeartbeats 650000

abbrev Formula := CNF Nat

def centerSyntax (c : Clause Nat) : Bool :=
  !c.isEmpty && c.all Prod.snd && decide (c.length ≤ 3)

def centerNames (c : Clause Nat) : List Nat := c.map Prod.fst

def negativePair (r : Clause Nat) : Bool :=
  decide (r.length = 2) && r.all (fun l => !l.2)

def reverseNeeded (c r : Clause Nat) : Bool :=
  negativePair r && !(centerNames c).contains (r.headD (0,false)).1

def orientFrom (c r : Clause Nat) : Clause Nat :=
  if reverseNeeded c r then r.reverse else r

/-- Identical copies of the nominated row are harmless to remove. All
other clauses remain in their original relative order. -/
def raiseCenter (f : Formula) (c : Clause Nat) : Formula :=
  c :: f.filter (fun r => !(r == c))

def prepare (f : Formula) (c : Clause Nat) : Formula :=
  (raiseCenter f c).map (orientFrom c)

private theorem orient_eval (c r : Clause Nat) (a : Nat → Bool) :
    (orientFrom c r).eval a = r.eval a := by
  unfold orientFrom
  split
  · apply Bool.eq_iff_iff.mpr
    simp only [Clause.eval_eq_true_iff,List.mem_reverse]
  · rfl

private theorem raise_mem {f : Formula} {c : Clause Nat} (present : c ∈ f) (r : Clause Nat) :
    r ∈ raiseCenter f c ↔ r ∈ f := by
  by_cases same : r = c
  · subst r
    simp [raiseCenter,present]
  · simp [raiseCenter,same]

/-- The promotion and edge reorientation preserve every total assignment,
not just the satisfiability bit. -/
theorem prepare_eval {f : Formula} {c : Clause Nat} (present : c ∈ f) (a : Nat → Bool) :
    (prepare f c).eval a = f.eval a := by
  have orient : (prepare f c).eval a = (raiseCenter f c).eval a := by
    simp only [prepare,CNF.eval,List.all_map,Function.comp_def,orient_eval]
  rw [orient]
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,raise_mem present]

def admissible (f : Formula) (c : Clause Nat) : Bool :=
  centerSyntax c && SideProjectionStar.recognizes (prepare f c)

def firstCenter (f : Formula) : Option (Clause Nat) := f.find? (admissible f)

def selectInput (f : Formula) : Option Formula :=
  if SideProjectionStar.recognizes f then some f else (firstCenter f).map (prepare f)

def run (f : Formula) : Option Bool :=
  (selectInput f).bind SideProjection.solveCNF

/-- A promise independent of the solver's result. The second alternative
only reads candidate center rows and checks the prepared star structure. -/
def ExtendedFamily (f : Formula) : Prop :=
  SideProjectionStar.Family f ∨
    ∃ c ∈ f, centerSyntax c = true ∧ SideProjectionStar.Family (prepare f c)

private theorem found_data {f : Formula} {c : Clause Nat} (found : firstCenter f = some c) :
    c ∈ f ∧ centerSyntax c = true ∧ SideProjectionStar.Family (prepare f c) := by
  have hit : admissible f c = true := List.find?_some (p := admissible f) found
  have ⟨valid,shape⟩ := (Bool.and_eq_true _ _).mp hit
  exact ⟨List.mem_of_find?_eq_some found,valid,(SideProjectionStar.recognizes_exact _).mp shape⟩

theorem select_exists_iff (f : Formula) :
    (∃ g, selectInput f = some g) ↔ ExtendedFamily f := by
  cases original : SideProjectionStar.recognizes f with
  | true =>
    have family := (SideProjectionStar.recognizes_exact f).mp original
    simp only [selectInput,original,ite_true]
    exact ⟨fun _ => Or.inl family,fun _ => ⟨f,rfl⟩⟩
  | false =>
    have notOriginal : ¬ SideProjectionStar.Family f := by
      intro h
      rw [← SideProjectionStar.recognizes_exact,original] at h
      contradiction
    cases first : firstCenter f with
    | none =>
      constructor
      · rintro ⟨g, hg⟩
        simp only [selectInput,original,Bool.false_eq_true,ite_false,first,Option.map_none,reduceCtorEq] at hg
      · rintro (old | ⟨c,present,valid,shape⟩)
        · exact (notOriginal old).elim
        · have hit : admissible f c = true :=
            (Bool.and_eq_true _ _).mpr ⟨valid,(SideProjectionStar.recognizes_exact _).mpr shape⟩
          exact (List.find?_eq_none.mp first c present hit).elim
    | some c =>
      have ⟨present,valid,shape⟩ := found_data first
      constructor
      · exact fun _ => Or.inr ⟨c,present,valid,shape⟩
      · intro _
        refine ⟨prepare f c,?_⟩
        simp only [selectInput,original,Bool.false_eq_true,ite_false,first,Option.map_some]

theorem selected_exact {f g : Formula} (hit : selectInput f = some g) :
    SideProjectionStar.Family g ∧ ∀ a, g.eval a = f.eval a := by
  cases original : SideProjectionStar.recognizes f with
  | true =>
    have eq : f = g := by simpa only [selectInput,original,ite_true,Option.some.injEq] using hit
    subst g
    exact ⟨(SideProjectionStar.recognizes_exact _).mp original,fun _ => rfl⟩
  | false =>
    cases first : firstCenter f with
    | none => simp [selectInput,original,first] at hit
    | some c =>
      have eq : prepare f c = g := by
        simpa only [selectInput,original,Bool.false_eq_true,ite_false,first,Option.map_some,Option.some.injEq] using hit
      subst g
      exact ⟨(found_data first).2.2,prepare_eval (found_data first).1⟩

theorem retains_original {f : Formula} (old : SideProjectionStar.Family f) :
    run f = SideProjection.solveCNF f := by
  simp only [run,selectInput,(SideProjectionStar.recognizes_exact f).mpr old,ite_true,Option.bind_some]

theorem run_sound {f : Formula} {b : Bool} (hit : run f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,selected,out⟩ := Option.bind_eq_some_iff.mp hit
  exact (SideProjection.solveCNF_exact out).trans
    (exists_congr (fun a => by rw [(selected_exact selected).2 a]))

theorem returns_on_extended {f : Formula} (h : ExtendedFamily f) :
    ∃ b, run f = some b ∧ (b = true ↔ f.Satisfiable) := by
  obtain ⟨g,selected⟩ := (select_exists_iff f).mpr h
  obtain ⟨b,checked,_⟩ := SideProjectionStar.returns_on_family (selected_exact selected).1
  have hit : run f = some b := Option.bind_eq_some_iff.mpr ⟨g,selected,checked⟩
  exact ⟨b,hit,run_sound hit⟩

end CanonicalResidual.Coverage.ReorientedSideStar

