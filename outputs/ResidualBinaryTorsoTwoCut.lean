import ResidualBinaryTorsoArticulationSweepActual

/-! Compute all four phases on each incidence component after removing two
shared names. Keep the original signed rows while discovering the components. -/
namespace CanonicalResidual.BinaryTorsoPath.TwoCut

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows mem_local mem_outside bits bits_complete)
open PhaseJoin.Cofactor
open ProjectionWidth.RelativeBorder.Search (fuel)
open TwoTerminal.SignedIncidence.Components (discover discover_mem catalogue_ready catalogue_closed)
open CanonicalResidual.ProjectionWidth.HullSplit (meet)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator
  (either either_true either_false)

abbrev Pins := Nat × Nat
abbrev Bits := Bool × Bool
abbrev Query := CNF Nat × Pins
abbrev Profile := (Option Bool × Option Bool) × (Option Bool × Option Bool)
abbrev Reports := CNF Nat × List Profile

local notation "priorSolve" => Articulation.Contraction.Sweep.solve
local notation "priorExact" => Articulation.Contraction.Sweep.solve_exact
local notation "priorCoverage" => Articulation.Contraction.Sweep.Coverage
local notation "priorTotal" => Articulation.Contraction.Sweep.solve_total

def hidden (q : Query) : Trim.Query :=
  (q.1,q.1.distinctVars.filter fun v => v != q.2.1 && v != q.2.2)

def regions (q : Query) : List Names := discover (hidden q)

def arms (q : Query) : List (CNF Nat) := (regions q).map (localRows q.1)

def guard (q : Query) : CNF Nat := Trim.header (hidden q)

def assignment (p : Pins) (b : Bits) (v : Nat) : Bool := if v == p.1 then b.1 else b.2

def admits (q : Query) (b : Bits) : Prop :=
  ∃ a : Nat → Bool,q.1.eval a = true ∧ a q.2.1 = b.1 ∧ a q.2.2 = b.2

def withBits (q : Query) (b : Bits) : CNF Nat := [(q.2.1,b.1)] :: [(q.2.2,b.2)] :: q.1

def tabulate (a : Bits → Option Bool) : Profile :=
  ((a (false,false),a (false,true)),(a (true,false),a (true,true)))

def valueAt (b : Bits) (p : Profile) : Option Bool :=
  let a := if b.1 then p.2 else p.1
  if b.2 then a.2 else a.1

def localProfile (q : Query) : Profile := tabulate fun b => priorSolve (withBits q b)

def prepare (q : Query) : Reports :=
  (guard q,(arms q).map fun f => localProfile (f,q.2))

def checkAt (p : Pins) (b : Bits) (r : Reports) : Option Bool :=
  if r.1.eval (assignment p b) then meet (r.2.map (valueAt b)) else some false

def finish (p : Pins) (r : Reports) : Profile := tabulate fun b => checkAt p b r

def inspect (q : Query) : Profile := finish q.2 (prepare q)

def tryPins (q : Query) : Option Bool :=
  if q.2.1 == q.2.2 then none else
    let p := inspect q
    either (bits.map fun b => valueAt b p)

def candidates (f : CNF Nat) : List Pins :=
  let vs := f.distinctVars
  vs.flatMap fun v => vs.map (v,·)

def attempt (f : CNF Nat) : Option Bool := (candidates f).findSome? (fun p => tryPins (f,p))

def CoveredAt (q : Query) : Prop :=
  q.2.1 ≠ q.2.2 ∧ ∀ f ∈ arms q,∀ b,priorCoverage (withBits (f,q.2) b)

def HasPair (f : CNF Nat) : Prop := ∃ p ∈ candidates f,CoveredAt (f,p)

@[simp] theorem value_tabulate (a : Bits → Option Bool) (b : Bits) :
    valueAt b (tabulate a) = a b := by
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem hidden_exact (q : Query) (v : Nat) :
    v ∈ (hidden q).2 ↔ v ∈ q.1.distinctVars ∧ v ≠ q.2.1 ∧ v ≠ q.2.2 := by
  simp [hidden,Bool.and_eq_true]

theorem region_closed {q : Query} {s : Names} (hs : s ∈ regions q) {r : Clause Nat}
    (hr : r ∈ localRows q.1 s) {l : Literal Nat} (hl : l ∈ r) (off : l.1 ≠ q.2.1 ∧ l.1 ≠ q.2.2) :
    l.1 ∈ s := by
  have live : l.1 ∈ q.1.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,l.2,hl⟩)
  exact catalogue_closed (discover_mem.mp hs) r hr l hl ((hidden_exact q l.1).mpr ⟨live,off⟩)

private theorem block_scope {q : Query} {s : Names} (h : s ∈ regions q) :
    q.2.1 ∉ s ∧ q.2.2 ∉ s := by
  have prop {v : Nat} (hv : v ∈ s) : v ≠ q.2.1 ∧ v ≠ q.2.2 :=
    ((hidden_exact q v).mp (Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp h) hv)).2).2
  exact ⟨fun hv => (prop hv).1 rfl,fun hv => (prop hv).2 rfl⟩

private theorem project_admits {q : Query} {s : Names} (distinct : q.2.1 ≠ q.2.2)
    (noLeft : q.2.1 ∉ s) (noRight : q.2.2 ∉ s)
    (scope : ∀ v ∈ q.1.vars,v ∈ s ∨ v = q.2.1 ∨ v = q.2.2) (b : Bits) :
    PhaseJoin.Cofactor.project q.1.eval s (assignment q.2 b) = true ↔ admits q b := by
  rw [PhaseJoin.Cofactor.project_exact]
  have atLeft : assignment q.2 b q.2.1 = b.1 := by simp [assignment]
  have atRight : assignment q.2 b q.2.2 = b.2 := by simp [assignment,Ne.symm distinct]
  constructor
  · rintro ⟨a,same,model⟩
    exact ⟨a,model,(same _ noLeft).trans atLeft,(same _ noRight).trans atRight⟩
  · rintro ⟨a,model,hx,hy⟩
    classical
    let w (v : Nat) := if v ∈ s then a v else assignment q.2 b v
    refine ⟨w,fun v off => by simp [w,off],?_⟩
    have same : q.1.eval w = q.1.eval a := by
      apply CNF.eval_congr
      intro v used
      rcases scope v used with here | onLeft | onRight
      · simp [w,here]
      · simp [w,onLeft,noLeft,atLeft,hx]
      · simp [w,onRight,noRight,atRight,hy]
    exact same.trans model

theorem admits_iff_arms {q : Query} (distinct : q.2.1 ≠ q.2.2) (b : Bits) :
    admits q b ↔ (guard q).eval (assignment q.2 b) = true ∧ ∀ f ∈ arms q,admits (f,q.2) b := by
  let h := hidden q
  let initial := assignment q.2 b
  have noLeft : q.2.1 ∉ h.2 := fun mem => ((hidden_exact q _).mp mem).2.1 rfl
  have noRight : q.2.2 ∉ h.2 := fun mem => ((hidden_exact q _).mp mem).2.2 rfl
  have scope : ∀ v ∈ q.1.vars,v ∈ h.2 ∨ v = q.2.1 ∨ v = q.2.2 := by
    intro v hv
    by_cases x : v = q.2.1
    · exact .inr (.inl x)
    · by_cases y : v = q.2.2
      · exact .inr (.inr y)
      · exact .inl ((hidden_exact q v).mpr ⟨CNF.mem_distinctVars.mpr hv,x,y⟩)
  have properties {s : Names} (hs : s ∈ regions q) :
      ∀ v ∈ (localRows q.1 s).vars,v ∈ s ∨ v = q.2.1 ∨ v = q.2.2 := by
    intro v hv
    obtain ⟨r,hr,bit,used⟩ := CNF.mem_vars.mp hv
    by_cases x : v = q.2.1
    · exact .inr (.inl x)
    · by_cases y : v = q.2.2
      · exact .inr (.inr y)
      · exact .inl (region_closed hs hr used ⟨x,y⟩)
  have localIff {s : Names} (hs : s ∈ regions q) :
      PhaseJoin.Cofactor.project (localRows q.1 s).eval s initial = true ↔ admits (localRows q.1 s,q.2) b :=
    project_admits (q := (localRows q.1 s,q.2)) distinct (block_scope hs).1 (block_scope hs).2
      (properties hs) b
  have splitEq := Blocks.plan_project (fuel h) h initial
  rw [project_components (Blocks.plan_private (catalogue_ready h))] at splitEq
  simp only [Blocks.plan,List.all_cons,PhaseJoin.Cofactor.project,List.all_map,
    Function.comp_def,Blocks.piece] at splitEq
  change ((guard q).eval initial && (Blocks.blocks (fuel h) h).all
    (fun s => PhaseJoin.Cofactor.project (localRows q.1 s).eval s initial)) =
      PhaseJoin.Cofactor.project q.1.eval h.2 initial at splitEq
  rw [← project_admits (q := q) distinct noLeft noRight scope b,← splitEq,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨head,body⟩
    refine ⟨head,?_⟩
    intro f hf
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hf
    exact (localIff hs).mp (body s (discover_mem.mp hs))
  · rintro ⟨head,body⟩
    refine ⟨head,?_⟩
    intro s hs
    have found : s ∈ regions q := discover_mem.mpr hs
    exact (localIff found).mpr (body _ (List.mem_map_of_mem found))

theorem withBits_exact (q : Query) (b : Bits) : (withBits q b).Satisfiable ↔ admits q b := by
  simp only [withBits,admits,CNF.Satisfiable,CNF.eval_cons,Bool.and_eq_true,
    Clause.eval_cons,Clause.eval_nil,Bool.or_false,Literal.eval]
  constructor
  · rintro ⟨a,hx,hy,ma⟩
    exact ⟨a,ma,by simpa using hx,by simpa using hy⟩
  · rintro ⟨a,ma,hx,hy⟩
    exact ⟨a,by simp [hx],by simp [hy],ma⟩

theorem localProfile_exact {q : Query} {b : Bits} {a : Bool}
    (h : valueAt b (localProfile q) = some a) : a = true ↔ admits q b := by
  rw [localProfile,value_tabulate] at h
  exact (priorExact h).trans (withBits_exact q b)

theorem inspect_exact {q : Query} (ne : q.2.1 ≠ q.2.2) {b : Bits} {a : Bool}
    (answer : valueAt b (inspect q) = some a) : a = true ↔ admits q b := by
  rw [admits_iff_arms ne b]
  rw [inspect,finish,value_tabulate,checkAt] at answer
  split at answer
  · rename_i guardOK
    dsimp only [prepare] at guardOK answer
    unfold meet at answer
    split at answer
    · rename_i denied
      obtain rfl := Option.some.inj answer
      have := List.contains_iff_mem.mp denied
      obtain ⟨f,hf,bad⟩ := List.mem_map.mp (by
        simpa only [List.map_map,Function.comp_def] using this :
          some false ∈ (arms q).map fun f => valueAt b (localProfile (f,q.2)))
      constructor
      · intro wrong
        cases wrong
      · rintro ⟨_,all⟩
        exact Bool.noConfusion ((localProfile_exact bad).mpr (all f hf))
    · split at answer
      · rename_i everyone
        obtain rfl := Option.some.inj answer
        refine ⟨fun _ => ⟨guardOK,?_⟩,fun _ => rfl⟩
        intro f used
        have inReports : valueAt b (localProfile (f,q.2)) ∈
            ((arms q).map fun f => localProfile (f,q.2)).map (valueAt b) :=
          List.mem_map_of_mem (List.mem_map_of_mem used)
        exact (localProfile_exact (beq_iff_eq.mp (List.all_eq_true.mp everyone _ inReports))).mp rfl
      · contradiction
  · rename_i guardNo
    obtain rfl := Option.some.inj answer
    refine ⟨?_,fun h => (guardNo h.1).elim⟩
    intro wrong
    cases wrong

theorem tryPins_exact {q : Query} {a : Bool} (h : tryPins q = some a) :
    a = true ↔ q.1.Satisfiable := by
  unfold tryPins at h
  split at h
  · contradiction
  · rename_i ne
    have apart : q.2.1 ≠ q.2.2 := by simpa using ne
    cases a
    · refine ⟨?_,?_⟩
      · intro impossible
        cases impossible
      · rintro ⟨model,yes⟩
        let p : Bits := (model q.2.1,model q.2.2)
        have hbad := (either_false _).mp h _ (List.mem_map_of_mem (bits_complete p.1 p.2))
        exact Bool.noConfusion ((inspect_exact apart hbad).mpr ⟨model,yes,rfl,rfl⟩)
    · refine ⟨fun _ => ?_,fun _ => rfl⟩
      obtain ⟨b,_,hb⟩ := List.mem_map.mp ((either_true _).mp h)
      obtain ⟨a,yes,_,_⟩ := (inspect_exact apart hb).mp rfl
      exact ⟨a,yes⟩

theorem attempt_exact {f : CNF Nat} {a : Bool} (h : attempt f = some a) :
    a = true ↔ f.Satisfiable := by
  obtain ⟨p,_,hit⟩ := List.exists_of_findSome?_eq_some h
  exact tryPins_exact hit

theorem attempt_of_tryPins {f : CNF Nat} {p : Pins} {b : Bool} (used : p ∈ candidates f)
    (hit : tryPins (f,p) = some b) : attempt f = some b := by
  cases h : attempt f with
  | some a =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((attempt_exact h).trans (tryPins_exact hit).symm))
  | none =>
    rw [List.findSome?_eq_none_iff.mp h _ used] at hit
    contradiction

theorem mem_candidates {f : CNF Nat} {p : Pins} :
    p ∈ candidates f ↔ p.1 ∈ f.distinctVars ∧ p.2 ∈ f.distinctVars := by
  constructor
  · intro use
    obtain ⟨v,hv,listed⟩ := List.mem_flatMap.mp use
    obtain ⟨w,hww,eq⟩ := List.mem_map.mp listed
    subst p
    exact ⟨hv,hww⟩
  · rintro ⟨h1,h2⟩
    exact List.mem_flatMap.mpr ⟨p.1,h1,List.mem_map.mpr ⟨p.2,h2,Prod.eta _⟩⟩

private theorem meet_total (r : List (Option Bool)) (definite : ∀ a ∈ r,∃ b,a = some b) :
    ∃ a,meet r = some a := by
  unfold meet
  split
  · exact ⟨false,rfl⟩
  · rename_i no
    have all : r.all (· == some true) = true := by
      apply List.all_eq_true.mpr
      intro a used
      obtain ⟨b,rfl⟩ := definite a used
      cases b
      · exact (no (List.contains_iff_mem.mpr used)).elim
      · rfl
    exact ⟨true,by rw [ite_eq_left all]⟩

theorem inspect_total {q : Query} (wide : ∀ r ∈ q.1,r.length ≤ 3) (cover : CoveredAt q)
    (b : Bits) : ∃ a,valueAt b (inspect q) = some a := by
  rw [inspect,finish,value_tabulate,checkAt]
  split
  · apply meet_total
    intro a ar
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ar
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hp
    rw [localProfile,value_tabulate]
    apply priorTotal ?_ (cover.2 f hf b)
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Nat.succ_le_succ (Nat.zero_le _)
      · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hf
        exact wide r (mem_local.mp hr).1
  · exact ⟨false,rfl⟩

theorem tryPins_total {q : Query} (wide : ∀ r ∈ q.1,r.length ≤ 3) (cover : CoveredAt q) :
    ∃ a,tryPins q = some a := by
  have ne : (q.2.1 == q.2.2) = false := by simpa using cover.1
  rw [tryPins,ne]
  let results := bits.map fun b => valueAt b (inspect q)
  by_cases yes : some true ∈ results
  · exact ⟨true,(either_true _).mpr yes⟩
  · refine ⟨false,(either_false _).mpr ?_⟩
    intro r hr
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hr
    obtain ⟨v,out⟩ := inspect_total wide cover b
    cases v
    · exact out
    · exact (yes (out ▸ List.mem_map_of_mem hb)).elim

theorem attempt_total {f : CNF Nat} (wide : ∀ r ∈ f,r.length ≤ 3) (cover : HasPair f) :
    ∃ a,attempt f = some a := by
  obtain ⟨p,used,shape⟩ := cover
  obtain ⟨v,hv⟩ := tryPins_total wide shape
  exact ⟨v,attempt_of_tryPins used hv⟩

end CanonicalResidual.BinaryTorsoPath.TwoCut
