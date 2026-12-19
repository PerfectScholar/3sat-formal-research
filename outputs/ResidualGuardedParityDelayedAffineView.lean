import ResidualGuardedParityDelayedSyndromeReduced

/-! Read observable bits as affine forms of the independent coordinates of a factored product. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView

open Cofactor (Assignment AgreesOutside)
open AffineRows (Equations Eqn)
open Cslib.Logic.PL

abbrev View := Nat → Eqn
abbrev Entry := Joint × Equations

def value (e : Eqn) (x : Assignment) : Bool := (e.vars.map x).sum + e.rhs

def decode (view : View) (x : Assignment) : Assignment := fun v => value (view v) x

def observeBit (e : Eqn) (b : Bool) : Eqn := ⟨e.vars,b+e.rhs⟩

theorem observeBit_exact (e : Eqn) (b : Bool) (x : Assignment) :
    (observeBit e b).Holds x ↔ value e x = b := by
  unfold observeBit value AffineEquation.Holds
  change (e.vars.map x).sum = b+e.rhs ↔ (e.vars.map x).sum + e.rhs = b
  cases (e.vars.map x).sum <;> cases e.rhs <;> cases b <;> decide

abbrev keepRow := Syndrome.GuardBasis.insert

theorem keepRow_exact (G : Equations) (e : Eqn) (a : Assignment) :
    (keepRow G e).Holds a ↔ e.Holds a ∧ G.Holds a :=
  Syndrome.GuardBasis.insert_exact G e a

theorem keepRow_repeat (G : Equations) (e : Eqn) : keepRow (keepRow G e) e = keepRow G e := by
  have implied : AffineWidthTwo.implies (keepRow G e,e) = true :=
    (AffineWidthTwo.implies_exact _ _).mpr (fun a h => ((keepRow_exact G e a).mp h).1)
  exact ite_eq_left implied

theorem keepRow_length (G : Equations) (e : Eqn) : (keepRow G e).length ≤ G.length+1 :=
  Syndrome.GuardBasis.insert_length G e

def cover (fs : Body) (items : List Entry) (s : Joint) (x : Assignment) : Prop :=
  Holds fs x ∧ ∃ p ∈ items, p.1 = s ∧ p.2.Holds x

def visible (view : View) (fs : Body) (items : List Entry) (s : Joint) (names : List Nat)
    (a : Assignment) : Prop :=
  ∃ x, cover fs items s x ∧ ∀ v ∈ names, decode view x v = a v

theorem visible_project (view : View) (fs : Body) (items : List Entry) (s : Joint)
    (names hidden : List Nat) (a : Assignment) :
    visible view fs items s (names.filter (fun v => !hidden.contains v)) a ↔
      ∃ b, AgreesOutside hidden b a ∧ visible view fs items s names b := by
  constructor
  · rintro ⟨x,h,agree⟩
    let b : Assignment := fun v => if v ∈ hidden then decode view x v else a v
    refine ⟨b,?_,x,h,?_⟩
    · intro v outside
      simp [b,outside]
    · intro v hv
      by_cases hn : v ∈ hidden
      · simp [b,hn]
      · simpa only [b,ite_eq_right hn] using agree v (by simp [hv,hn])
  · rintro ⟨b,agree,x,h,old⟩
    refine ⟨x,h,?_⟩
    intro v hv
    have parts := List.mem_filter.mp hv
    have outside : v ∉ hidden := by simpa using parts.2
    exact (old v parts.1).trans (agree v outside)

def choices (view : View) (e : Event) (p : Entry) : List Entry :=
  if step e p.1 false = step e p.1 true then [(step e p.1 false,p.2)]
  else [(step e p.1 false,keepRow p.2 (observeBit (view e.2.1) false)),
    (step e p.1 true,keepRow p.2 (observeBit (view e.2.1) true))]

private theorem with_bit (v : Eqn) (b : Bool) (G : Equations) (a : Assignment) :
    (keepRow G (observeBit v b)).Holds a ↔ value v a = b ∧ G.Holds a := by
  rw [keepRow_exact,observeBit_exact]

theorem choices_exact (view : View) (e : Event) (p : Entry) (s : Joint) (a : Assignment) :
    (∃ z ∈ choices view e p, z.1 = s ∧ z.2.Holds a) ↔
      step e p.1 (decode view a e.2.1) = s ∧ p.2.Holds a := by
  by_cases independent : step e p.1 false = step e p.1 true
  · have branch (b : Bool) : step e p.1 b = step e p.1 false := by cases b <;> simp [independent]
    rw [choices,ite_eq_left independent,branch (decode view a e.2.1)]
    simp
  · rw [choices,ite_eq_right independent]
    cases h : decode view a e.2.1
    · have valueEq : value (view e.2.1) a = false := h
      simp [with_bit,valueEq]
    · have valueEq : value (view e.2.1) a = true := h
      simp [with_bit,valueEq]

def advance (view : View) (fs : Body) (e : Event) (ps : List Entry) : List Entry :=
  ((ps.flatMap (choices view e)).filter fun p => Syndrome.acceptsComponentRows p.2 fs).dedup

theorem advance_exact (view : View) (fs : Body) (valid : Valid fs) (e : Event)
    (ps : List Entry) (s : Joint) (a : Assignment) :
    cover fs (advance view fs e ps) s a ↔
      ∃ q, cover fs ps q a ∧ step e q (decode view a e.2.1) = s := by
  constructor
  · rintro ⟨whole,z,hz,key,rows⟩
    obtain ⟨p,hp,fromP⟩ := List.mem_flatMap.mp (List.mem_filter.mp (List.mem_dedup.mp hz)).1
    obtain ⟨hit,loc⟩ := (choices_exact view e p s a).mp ⟨z,fromP,key,rows⟩
    exact ⟨p.1,⟨whole,p,hp,rfl,loc⟩,hit⟩
  · rintro ⟨q,⟨whole,p,hp,rfl,rows⟩,hit⟩
    obtain ⟨z,hz,key,ok⟩ := (choices_exact view e p s a).mpr ⟨hit,rows⟩
    have enabled := (Syndrome.acceptsComponentRows_exact z.2 fs valid).mpr ⟨a,whole,ok⟩
    exact ⟨whole,z,List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨p,hp,hz⟩,enabled⟩),key,ok⟩

def run (view : View) (fs : Body) (ss : List Event) (ps : List Entry) : List Entry :=
  ss.foldl (fun frontier e => advance view fs e frontier) ps

theorem run_exact (view : View) (fs : Body) (valid : Valid fs) (ss : List Event)
    (ps : List Entry) (s : Joint) (a : Assignment) :
    cover fs (run view fs ss ps) s a ↔
      ∃ q, cover fs ps q a ∧ history ss (decode view a) q = s := by
  induction ss generalizing ps with
  | nil => simp [run,history]
  | cons e ss ih =>
    change cover fs (run view fs ss (advance view fs e ps)) s a ↔ _
    rw [ih]
    constructor
    · rintro ⟨q,done,hit⟩
      obtain ⟨p,fromP,next⟩ := (advance_exact view fs valid e ps q a).mp done
      exact ⟨p,fromP,by simpa only [history,List.foldl_cons,next] using hit⟩
    · rintro ⟨p,fromP,hit⟩
      exact ⟨_,(advance_exact view fs valid e ps _ a).mpr ⟨p,fromP,rfl⟩,hit⟩

def solve (view : View) (fs : Body) (ss : List Event) (ps : List Entry) : Bool :=
  (run view fs ss ps).any (fun p => accepts p.1 && Syndrome.acceptsComponentRows p.2 fs)

theorem solve_exact (view : View) (fs : Body) (valid : Valid fs) (ss : List Event)
    (ps : List Entry) :
    solve view fs ss ps = true ↔
      ∃ a q, cover fs ps q a ∧ accepts (history ss (decode view a) q) = true := by
  simp only [solve,List.any_eq_true,Bool.and_eq_true_iff]
  constructor
  · rintro ⟨p,hp,yes,feasible⟩
    obtain ⟨a,body,guard⟩ := (Syndrome.acceptsComponentRows_exact p.2 fs valid).mp feasible
    obtain ⟨q,old,hit⟩ := (run_exact view fs valid ss ps p.1 a).mp ⟨body,p,hp,rfl,guard⟩
    exact ⟨a,q,old,hit.symm ▸ yes⟩
  · rintro ⟨a,q,old,yes⟩
    obtain ⟨body,p,hp,state,guard⟩ := (run_exact view fs valid ss ps _ a).mpr ⟨q,old,rfl⟩
    exact ⟨p,hp,state.symm ▸ yes,(Syndrome.acceptsComponentRows_exact p.2 fs valid).mpr ⟨a,body,guard⟩⟩

private theorem fresh_of_agree (G : Equations) (fs : Body) (valid : Valid fs)
    (hidden : List Nat) (fresh : ∀ v ∈ support fs, v ∉ hidden) (a : Assignment) :
    (Holds fs a ∧ (AffineRows.project G hidden).Holds a) ↔
      ∃ b, AgreesOutside hidden b a ∧ Holds fs b ∧ G.Holds b := by
  rw [AffineRows.project_exact]
  have same (b : Assignment) (agrees : AgreesOutside hidden b a) : Holds fs b ↔ Holds fs a := by
    unfold Holds
    apply forall_congr'
    intro f
    apply forall_congr'
    intro hf
    exact local_congr (valid.1 f hf) (fun v hv => agrees v (fresh v (mem_support.mpr ⟨f,hf,hv⟩)))
  constructor
  · rintro ⟨here,b,agrees,rows⟩
    exact ⟨b,agrees,(same b agrees).mpr here,rows⟩
  · rintro ⟨b,agrees,there,rows⟩
    exact ⟨(same b agrees).mp there,b,agrees,rows⟩

theorem forget_latent (view : View) (fs : Body) (valid : Valid fs) (G : Equations)
    (visibleNames hidden : List Nat) (fresh : ∀ v ∈ support fs, v ∉ hidden)
    (unused : ∀ name ∈ visibleNames, ∀ v ∈ (view name).vars, v ∉ hidden) (a : Assignment) :
    (∃ x, Holds fs x ∧ (AffineRows.project G hidden).Holds x ∧
      ∀ v ∈ visibleNames, decode view x v = a v) ↔
    (∃ x, Holds fs x ∧ G.Holds x ∧ ∀ v ∈ visibleNames, decode view x v = a v) := by
  constructor
  · rintro ⟨x,body,projected,shown⟩
    obtain ⟨b,agree,sat,rows⟩ := (fresh_of_agree G fs valid hidden fresh x).mp ⟨body,projected⟩
    refine ⟨b,sat,rows,?_⟩
    intro name hn
    change ((view name).vars.map b).sum + (view name).rhs = a name
    rw [List.map_congr_left (fun v hv => agree v (unused name hn v hv))]
    exact shown name hn
  · rintro ⟨x,body,rows,shown⟩
    exact ⟨x,body,(AffineRows.project_exact G hidden x).mpr ⟨x,fun _ _ => rfl,rows⟩,shown⟩

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView.visible_project
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView.keepRow_repeat
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView.run_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView.solve_exact
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.AffineView.forget_latent
