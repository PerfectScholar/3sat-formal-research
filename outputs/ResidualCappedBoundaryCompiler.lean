import ResidualRelativePositiveBoundaryNative

/-! Compile a bounded list of signed conjunctions relative to a binary context. -/
namespace CanonicalResidual.CappedBoundaryCompiler

open Cslib.Logic.PL
open BoundaryStates (Fits MajorityClosed PairTests extendFromPairTests)
open SameScopeTrim (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)

abbrev Cubes := List (Clause Nat)
abbrev Query := CNF Nat × Cubes

def Holds (ps : Cubes) (a : Nat → Bool) : Prop := ∃ p ∈ ps, Fits a p

def Models (q : Query) (a : Nat → Bool) : Prop := q.1.eval a = true ∧ Holds q.2 a

def names (ps : Cubes) : Names := (ps.flatMap (List.map Prod.fst)).dedup

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def implied (o : Oracle) (ps : Cubes) (c : Clause Nat) : Bool :=
  ps.all fun p => !(ProjectedPins.Shared.check o (p ++ c.map flip))

def hull (q : Query) : CNF Nat :=
  let o := build q.1
  (BinaryCoreSummary.catalog (names q.2)).filter (implied o q.2)

def search : Nat → Oracle → Cubes → Clause Nat → Bool
  | _, o, [], pins => ProjectedPins.Shared.check o pins
  | 0, _, _ :: _, _ => false
  | k+1, o, p :: ps, pins =>
    ProjectedPins.Shared.check o pins && p.any (fun l => search k o ps (flip l :: pins))

def validate (cap : Nat) (q : Query × CNF Nat) : Option (CNF Nat) :=
  if search cap (build (q.1.1 ++ q.2)) q.1.2 [] then none else some q.2

def compile (cap : Nat) (q : Query) : Option (CNF Nat) :=
  if q.2.length ≤ cap then validate cap (q,hull q) else none

def positive (ps : PositiveBoundary.Packets) : Cubes := ps.map (List.map (·,true))

set_option maxHeartbeats 1900000

private theorem check_exact {f : CNF Nat} (thin : ProjectedPins.Binary f) (p : Clause Nat) :
    ProjectedPins.Shared.check (build f) p = true ↔ ∃ a : Nat → Bool, f.eval a = true ∧ Fits a p := by
  rw [ProjectedPins.Shared.pairwise_extend thin,ProjectedPins.viable_exact thin]
  rfl

private theorem flip_fit (a : Nat → Bool) (l : Literal Nat) :
    a (flip l).1 = (flip l).2 ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨v,b⟩
  cases b <;> cases h : a v <;> simp [flip,h]

private theorem denied (a : Nat → Bool) (c : Clause Nat) :
    c.eval a = false ↔ Fits a (c.map flip) := by
  rw [Bool.eq_false_iff]
  change (¬ c.eval a = true) ↔ _
  rw [Clause.eval_eq_true_iff]
  simp only [not_exists,not_and,Fits,List.forall_mem_map,flip_fit]

private theorem fit_append (a : Nat → Bool) (p r : Clause Nat) :
    Fits a (p ++ r) ↔ Fits a p ∧ Fits a r := by
  simp only [Fits,List.forall_mem_append]

private theorem mem_names {ps : Cubes} {p : Clause Nat} {l : Literal Nat}
    (present : p ∈ ps) (used : l ∈ p) : l.1 ∈ names ps :=
  List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨p,present,List.mem_map_of_mem used⟩)

private theorem no_cons (p : Clause Nat) (ps : Cubes) (a : Nat → Bool) :
    ¬ Holds (p :: ps) a ↔ ¬ Fits a p ∧ ¬ Holds ps a := by
  constructor
  · intro no
    exact ⟨fun yes => no ⟨p,List.mem_cons_self,yes⟩,
      fun ⟨r,hr,hrFits⟩ => no ⟨r,List.mem_cons_of_mem _ hr,hrFits⟩⟩
  · rintro ⟨no,rest⟩ ⟨r,hr,yes⟩
    rcases List.mem_cons.mp hr with rfl | inside
    · exact no yes
    · exact rest ⟨r,inside,yes⟩

theorem positive_exact (ps : PositiveBoundary.Packets) (a : Nat → Bool) :
    Holds (positive ps) a ↔ PositiveBoundary.Holds ps a := by
  constructor
  · rintro ⟨p,hp,fit⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact ⟨r,hr,fun v hv => fit (v,true) (List.mem_map_of_mem hv)⟩
  · rintro ⟨r,hr,fit⟩
    refine ⟨_,List.mem_map_of_mem hr,?_⟩
    intro l hl
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hl
    exact fit v hv

theorem implied_exact {q : Query} (thin : ProjectedPins.Binary q.1) (c : Clause Nat) :
    implied (build q.1) q.2 c = true ↔ ∀ a, Models q a → c.eval a = true := by
  constructor
  · rintro test a ⟨model,p,hp,fit⟩
    apply Bool.eq_true_of_not_eq_false
    intro bad
    have yes := (check_exact thin _).mpr ⟨a,model,(fit_append ..).mpr ⟨fit,(denied a c).mp bad⟩⟩
    have no := List.all_eq_true.mp test p hp
    simp [yes] at no
  · intro valid
    apply List.all_eq_true.mpr
    intro p hp
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,model,fit⟩ := (check_exact thin _).mp yes
    obtain ⟨first,last⟩ := (fit_append ..).mp fit
    exact Bool.false_ne_true (((denied a c).mpr last).symm.trans (valid a ⟨model,p,hp,first⟩))

theorem hull_binary (q : Query) : ProjectedPins.Binary (hull q) :=
  fun c hc => ((BinaryCoreSummary.catalog_spec _ c).mp (List.mem_filter.mp hc).1).1

theorem hull_sound {q : Query} (thin : ProjectedPins.Binary q.1) {a : Nat → Bool}
    (ok : Models q a) : (hull q).eval a = true :=
  (CNF.eval_eq_true_iff ..).mpr fun c hc =>
    (implied_exact thin c).mp (List.mem_filter.mp hc).2 a ok

theorem hull_of_majority {q : Query} (thin : ProjectedPins.Binary q.1)
    (closed : MajorityClosed (Models q)) {a : Nat → Bool} (passes : (hull q).eval a = true) :
    Holds q.2 a := by
  let desired : Clause Nat := (names q.2).map fun v => (v,a v)
  have tests : PairTests (Models q) desired := by
    intro check small inside
    classical
    by_contra impossible
    let deny : Clause Nat := check.map flip
    have listed : deny ∈ BinaryCoreSummary.catalog (names q.2) := by
      apply (BinaryCoreSummary.catalog_spec ..).mpr
      refine ⟨by simpa [deny] using small,?_⟩
      intro l hl
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (inside _ hu)
      exact hv
    have blocked (b : Nat → Bool) (mb : Models q b) : deny.eval b = true := by
      apply Bool.eq_true_of_not_eq_false
      intro zero
      have hit : Fits b (deny.map flip) := (denied b deny).mp zero
      have same : deny.map flip = check := by
        simp [deny,List.map_map,Function.comp_def,flip]
      exact impossible ⟨b,mb,same ▸ hit⟩
    have keeps : deny ∈ hull q := List.mem_filter.mpr ⟨listed,(implied_exact thin deny).mpr blocked⟩
    have own : deny.eval a = false := by
      apply (denied a deny).mpr
      intro l hl
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hl
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp (inside _ hv)
      simp [flip]
    exact Bool.false_ne_true (own.symm.trans ((CNF.eval_eq_true_iff ..).mp passes deny keeps))
  obtain ⟨b,⟨_,p,hp,used⟩,agree⟩ := extendFromPairTests _ closed desired tests
  refine ⟨p,hp,fun l hl => ?_⟩
  have eq := agree (l.1,a l.1) (List.mem_map_of_mem (mem_names hp hl))
  exact eq.symm.trans (used l hl)

theorem summary_majority {q : Query} {g : CNF Nat} (thin : ProjectedPins.Binary q.1)
    (width : ProjectedPins.Binary g)
    (relative : ∀ a,q.1.eval a = true → (g.eval a = true ↔ Holds q.2 a)) :
    MajorityClosed (Models q) := by
  intro a b c ma mb mc
  have base := BinaryCoreSummary.widthTwo_majority q.1 thin a b c ma.1 mb.1 mc.1
  refine ⟨base,(relative _ base).mp ?_⟩
  exact BinaryCoreSummary.widthTwo_majority g width a b c
    ((relative a ma.1).mpr ma.2) ((relative b mb.1).mpr mb.2) ((relative c mc.1).mpr mc.2)

theorem search_exact {f : CNF Nat} (thin : ProjectedPins.Binary f) {cap : Nat}
    {ps : Cubes} (small : ps.length ≤ cap) (pins : Clause Nat) :
    search cap (build f) ps pins = true ↔
      ∃ a, f.eval a = true ∧ Fits a pins ∧ ¬ Holds ps a := by
  induction cap generalizing ps pins with
  | zero =>
    cases ps with
    | nil => simpa [search,Holds] using check_exact thin pins
    | cons p ps => simp at small
  | succ cap ih =>
    cases ps with
    | nil => simpa [search,Holds] using check_exact thin pins
    | cons p ps =>
      have rest : ps.length ≤ cap := Nat.le_of_succ_le_succ small
      simp only [search,Bool.and_eq_true,List.any_eq_true]
      constructor
      · rintro ⟨_,l,used,found⟩
        obtain ⟨a,model,fit,miss⟩ := (ih rest _).mp found
        refine ⟨a,model,fun v hv => fit v (List.mem_cons_of_mem _ hv),(no_cons ..).mpr ⟨?_,miss⟩⟩
        intro all
        exact (flip_fit a l).mp (fit _ List.mem_cons_self) (all l used)
      · rintro ⟨a,model,fit,miss⟩
        have no := (no_cons ..).mp miss
        classical
        have choose : ∃ l ∈ p, a l.1 ≠ l.2 := by
          by_contra absent
          exact no.1 (fun l hl => Classical.not_not.mp (fun bad => absent ⟨l,hl,bad⟩))
        obtain ⟨l,hl,noL⟩ := choose
        refine ⟨(check_exact thin _).mpr ⟨a,model,fit⟩, l,hl,(ih rest _).mpr ⟨a,model,?_,no.2⟩⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | inside
        · exact (flip_fit a l).mpr noL
        · exact fit w inside

private theorem hull_append_binary {q : Query} (thin : ProjectedPins.Binary q.1) :
    ProjectedPins.Binary (q.1 ++ hull q) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (thin c) (hull_binary q c)

theorem compile_exact {cap : Nat} {q : Query} {g : CNF Nat} (thin : ProjectedPins.Binary q.1)
    (done : compile cap q = some g) :
    ProjectedPins.Binary g ∧ ∀ a, q.1.eval a = true → (g.eval a = true ↔ Holds q.2 a) := by
  unfold compile at done
  split at done
  · rename_i small
    dsimp only [validate] at done
    by_cases hit : search cap (build (q.1 ++ hull q)) q.2 [] = true
    · rw [ite_eq_left hit] at done
      contradiction
    · rw [ite_eq_right hit] at done
      obtain rfl := (Option.some.inj done).symm
      refine ⟨hull_binary q,fun a model => ⟨fun passes => ?_,fun holds => hull_sound thin ⟨model,holds⟩⟩⟩
      by_contra no
      apply hit
      apply (search_exact (hull_append_binary thin) small []).mpr
      exact ⟨a,by simp [CNF.eval_append,model,passes],by simp [Fits],no⟩
  · contradiction

theorem compile_domain {cap : Nat} {q : Query} (thin : ProjectedPins.Binary q.1)
    (small : q.2.length ≤ cap) :
    (compile cap q).isSome = true ↔
      ∃ g : CNF Nat, ProjectedPins.Binary g ∧ ∀ a,q.1.eval a = true → (g.eval a = true ↔ Holds q.2 a) := by
  constructor
  · intro yes
    obtain ⟨g,done⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨g,compile_exact thin done⟩
  · rintro ⟨g,width,relative⟩
    have closed := summary_majority thin width relative
    have no : ¬ search cap (build (q.1 ++ hull q)) q.2 [] = true := by
      intro hit
      obtain ⟨a,passes,_,miss⟩ := (search_exact (hull_append_binary thin) small []).mp hit
      rw [CNF.eval_append,Bool.and_eq_true] at passes
      exact miss (hull_of_majority thin closed passes.2)
    simp only [compile,small,ite_true,validate,ite_eq_right no,Option.isSome_some]

end CanonicalResidual.CappedBoundaryCompiler
