import ResidualColourPaletteBoundaryGateCones

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Support

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay
open GuardImplicationTable (Oracle)

set_option maxRecDepth 6500
set_option maxHeartbeats 1600000

abbrev Bank := Cones.Bank
abbrev Table := GuardImplicationTable.Rows
abbrev Scope := Table × CNF Nat
abbrev Setup := Scope × Clause Nat
abbrev State := Scope × Clause Nat
abbrev Probe := Setup × Literal Nat
abbrev Test := State × Literal Nat

def compatible (q : Oracle × (Literal Nat × Literal Nat)) : Bool :=
  !UnitConsequences.rejects (q.1,[q.2.1,q.2.2])

def cache (q : Oracle × Clause Nat) : Table :=
  GuardImplicationTable.recordRows q.2 fun p => q.2.filter fun l => compatible (q.1,(p,l))

def setup (f : CNF Nat) : Setup :=
  let alphabet := GuardImplicationTable.vertices f
  ((cache (GuardImplicationTable.build (Cones.board f),alphabet),Cones.wide f),alphabet)

def allowedPair (t : Table) (p l : Literal Nat) : Bool := (GuardImplicationTable.read t p).contains l

def liveNeighbors (q : Test) : Clause Nat :=
  let neighbors := GuardImplicationTable.read q.1.1.1 q.2
  q.1.2.filter neighbors.contains

def supported (q : Test) : Bool :=
  let neighbors := liveNeighbors q
  q.1.1.2.all fun c => c.any neighbors.contains

theorem supported_exact (q : Test) :
    supported q = true ↔ ∀ c ∈ q.1.1.2, ∃ l ∈ c, l ∈ q.1.2 ∧ allowedPair q.1.1.1 q.2 l = true := by
  simp only [supported,liveNeighbors,allowedPair,List.all_eq_true,List.any_eq_true,
    List.contains_iff_mem,List.mem_filter]

def step (q : State) : Clause Nat := q.2.filter fun l => supported (q,l)

def initial (q : Probe) : Clause Nat := GuardImplicationTable.read q.1.1.1 q.2

def close (q : Probe) : Clause Nat := (fun w => step (q.1.1,w))^[q.1.2.length] (initial q)

def starved (q : Clause Nat × Clause Nat) : Bool := !(q.2.any q.1.contains)

def doomed (q : Probe) : Bool :=
  if allowedPair q.1.1.1 q.2 q.2 then
    let pool := close q
    q.1.1.2.any (fun c => starved (pool,c))
  else true

def denials (s : Setup) : CNF Nat :=
  (s.2.filter fun l => doomed (s,l)).map fun l => [flip l]

def feedback (b : Bank) : Bank := denials (setup b.flatten) :: b

def runBank (b : Bank) : Option Bool := (Cones.runBank (feedback b)).orElse fun _ => Cones.runBank b

def run (q : Input) : Option Bool := (Leaves.compile q).bind runBank

def Supported (s : Scope) (pool : Clause Nat) : Prop :=
  ∀ l ∈ pool, ∀ c ∈ s.2, ∃ r ∈ c, r ∈ pool ∧ allowedPair s.1 l r = true

def restrict (pool : Clause Nat) (f : CNF Nat) : CNF Nat :=
  f.map fun c => c.filter pool.contains

def revise (t : Table) (rows : CNF Nat) : CNF Nat :=
  rows.map fun c => c.filter fun l => rows.all (fun r => r.any (allowedPair t l))

theorem share_step (s : Scope) (pool : Clause Nat) :
    revise s.1 (restrict pool s.2) = restrict (step (s,pool)) s.2 := by
  simp only [revise,restrict,List.map_map,Function.comp_def,step]
  apply List.map_congr_left
  intro c _
  simp only [List.filter_filter]
  congr 1
  funext l
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,List.contains_iff_mem,List.mem_filter,List.all_map,List.all_eq_true,
    Function.comp_def,List.any_eq_true,supported_exact]
  constructor
  · rintro ⟨all,live⟩
    exact ⟨live,fun r hr => by
      obtain ⟨p,⟨hp,active⟩,ok⟩ := all r hr
      exact ⟨p,hp,active,ok⟩⟩
  · rintro ⟨live,all⟩
    exact ⟨fun r hr => by
      obtain ⟨p,hp,active,ok⟩ := all r hr
      exact ⟨p,⟨hp,active⟩,ok⟩,live⟩

theorem step_sublist (q : State) : (step q).Sublist q.2 := List.filter_sublist

theorem step_fixed_iff (s : Scope) (pool : Clause Nat) :
    step (s,pool) = pool ↔ Supported s pool := by
  constructor
  · intro fixed l used c hc
    have h : l ∈ step (s,pool) := fixed.symm ▸ used
    have covers : supported ((s,pool),l) = true := (List.mem_filter.mp h).2
    exact (supported_exact _).mp covers c hc
  · intro good
    apply List.filter_eq_self.mpr
    intro l hl
    exact (supported_exact _).mpr (good l hl)

private theorem close_fixed_after (s : Scope) (n : Nat) (pool : Clause Nat) (fits : pool.length ≤ n) :
    step (s,(fun w => step (s,w))^[n] pool) = (fun w => step (s,w))^[n] pool := by
  induction n generalizing pool with
  | zero =>
    have empty : pool = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero fits)
    subst pool
    rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    by_cases same : step (s,pool) = pool
    · have never (k : Nat) : (fun w => step (s,w))^[k] pool = pool := by
        induction k with
        | zero => rfl
        | succ k h => rw [Function.iterate_succ_apply',h]; exact same
      simp only [same,never]
    · have smaller : (step (s,pool)).length < pool.length :=
        lt_of_le_of_ne (step_sublist (s,pool)).length_le (fun e => same ((step_sublist (s,pool)).eq_of_length e))
      exact ih _ (by omega)

private theorem read_length (q : Oracle × Clause Nat) (p : Literal Nat) :
    (GuardImplicationTable.read (cache q) p).length ≤ q.2.length := by
  unfold cache
  rw [GuardImplicationTable.read_records]
  split
  · exact List.length_filter_le ..
  · exact Nat.zero_le _

theorem close_supported (f : CNF Nat) (p : Literal Nat) :
    Supported (setup f).1 (close (setup f,p)) :=
  (step_fixed_iff ..).mp (close_fixed_after _ _ _ (read_length _ p))

private theorem keep_subset {s : Scope} {prior pool : Clause Nat}
    (stable : Supported s prior) (sub : prior ⊆ pool) : prior ⊆ step (s,pool) := by
  intro l hl
  apply List.mem_filter.mpr
  refine ⟨sub hl,(supported_exact _).mpr ?_⟩
  intro c hc
  obtain ⟨r,hr,active,ok⟩ := stable l hl c hc
  exact ⟨r,hr,sub active,ok⟩

theorem close_greatest {q : Probe} {prior : Clause Nat}
    (stable : Supported q.1.1 prior) (sub : prior ⊆ initial q) : prior ⊆ close q := by
  have keep (n : Nat) : prior ⊆ (fun w => step (q.1.1,w))^[n] (initial q) := by
    induction n with
    | zero => exact sub
    | succ n ih => rw [Function.iterate_succ_apply']; exact keep_subset stable ih
  exact keep _

private theorem core_width (f : CNF Nat) : ∀ c ∈ Cones.board f,c.length ≤ 2 :=
  fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2

theorem compatible_exact (f : CNF Nat) (p l : Literal Nat) :
    compatible (GuardImplicationTable.build (Cones.board f),(p,l)) = true ↔
      UnitConsequences.Feasible (Cones.board f) [p,l] := by
  classical
  simp [compatible,← Bool.not_eq_true,UnitConsequences.rejects_exact (core_width f)]

theorem allowed_pair_exact {f : CNF Nat} {p l : Literal Nat}
    (pUsed : p ∈ (setup f).2) (lUsed : l ∈ (setup f).2) :
    allowedPair (setup f).1.1 p l = true ↔ UnitConsequences.Feasible (Cones.board f) [p,l] := by
  change ((GuardImplicationTable.read (cache
    (GuardImplicationTable.build (Cones.board f),GuardImplicationTable.vertices f)) p).contains l = true) ↔ _
  change p ∈ GuardImplicationTable.vertices f at pUsed
  unfold cache
  rw [GuardImplicationTable.read_records,ite_eq_left pUsed,List.contains_iff_mem,List.mem_filter]
  exact (and_iff_right lUsed).trans (compatible_exact ..)

private theorem pair_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true)
    {p l : Literal Nat} (pTrue : a p.1 = p.2) (lTrue : a l.1 = l.2) :
    UnitConsequences.Feasible (Cones.board f) [p,l] := by
  refine ⟨a,(CNF.eval_eq_true_iff ..).mpr (fun c hc => (CNF.eval_eq_true_iff ..).mp model c
    (List.mem_filter.mp hc).1),?_⟩
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> assumption

private theorem letter_in_alphabet {f : CNF Nat} {c : Clause Nat} {l : Literal Nat}
    (hc : c ∈ Cones.wide f) (hl : l ∈ c) : l ∈ (setup f).2 :=
  (GuardImplicationTable.vertices_mem f l).mpr (CNF.mem_vars.mpr ⟨c,(List.mem_filter.mp hc).1,l.2,hl⟩)

theorem model_survives {f : CNF Nat} {p : Literal Nat} {a : Nat → Bool} (pUsed : p ∈ (setup f).2)
    (model : f.eval a = true) (pTrue : a p.1 = p.2) {l : Literal Nat}
    (lUsed : l ∈ (setup f).2) (lTrue : a l.1 = l.2) : l ∈ close (setup f,p) := by
  let prior := (setup f).2.filter fun r => a r.1 == r.2
  have stable : Supported (setup f).1 prior := by
    intro u hu c hc
    obtain ⟨uUsed,uTrue⟩ := List.mem_filter.mp hu
    have yes := (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1
    obtain ⟨v,hv,vTrue⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have vUsed := letter_in_alphabet hc hv
    exact ⟨v,hv,List.mem_filter.mpr ⟨vUsed,beq_iff_eq.mpr vTrue⟩,
      (allowed_pair_exact uUsed vUsed).mpr (pair_model model (beq_iff_eq.mp uTrue) vTrue)⟩
  have start : prior ⊆ initial (setup f,p) := by
    intro u hu
    obtain ⟨used,on⟩ := List.mem_filter.mp hu
    exact List.contains_iff_mem.mp ((allowed_pair_exact pUsed used).mpr (pair_model model pTrue (beq_iff_eq.mp on)))
  exact close_greatest stable start (List.mem_filter.mpr ⟨lUsed,beq_iff_eq.mpr lTrue⟩)

private theorem flip_true_iff (a : Nat → Bool) (l : Literal Nat) :
    a (flip l).1 = (flip l).2 ↔ a l.1 ≠ l.2 := by
  rcases l with ⟨v,s⟩
  change a v = !s ↔ a v ≠ s
  cases s <;> cases a v <;> decide

theorem doomed_forces {f : CNF Nat} {p : Literal Nat} {a : Nat → Bool}
    (used : p ∈ (setup f).2) (failed : doomed (setup f,p) = true)
    (model : f.eval a = true) : a (flip p).1 = (flip p).2 := by
  apply (flip_true_iff ..).mpr
  intro on
  have self := (allowed_pair_exact used used).mpr (pair_model model on on)
  unfold doomed at failed
  rw [ite_eq_left self] at failed
  obtain ⟨c,hc,starve⟩ := List.any_eq_true.mp failed
  have pass := (CNF.eval_eq_true_iff ..).mp model c (List.mem_filter.mp hc).1
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp pass
  have stays := model_survives used model on (letter_in_alphabet hc hl) yes
  have pays : c.any (close (setup f,p)).contains = true := List.any_eq_true.mpr
    ⟨l,hl,List.contains_iff_mem.mpr stays⟩
  have no : starved (close (setup f,p),c) = false := by simp [starved,pays]
  exact Bool.false_ne_true (no.symm.trans starve)

theorem denials_model {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (denials (setup f)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  obtain ⟨used,failed⟩ := List.mem_filter.mp hp
  exact (Clause.eval_eq_true_iff ..).mpr ⟨flip p,by simp,doomed_forces used failed model⟩

theorem feedback_exact (b : Bank) (a : Nat → Bool) :
    CNF.eval a (feedback b).flatten = CNF.eval a b.flatten := by
  change CNF.eval a (denials (setup b.flatten) ++ b.flatten) = _
  rw [CNF.eval_append,Bool.eq_iff_iff,Bool.and_eq_true]
  exact ⟨And.right,fun h => ⟨denials_model h,h⟩⟩

theorem run_bank_exact {b : Bank} {r : Bool} (found : runBank b = some r) :
    r = true ↔ CNF.Satisfiable b.flatten := by
  cases first : Cones.runBank (feedback b) with
  | none => exact Cones.run_bank_exact (by simpa [runBank,first] using found)
  | some hit =>
    have answer : hit = r := by simpa [runBank,first] using found
    subst hit
    rw [Cones.run_bank_exact first]
    exact exists_congr fun a => by rw [feedback_exact]

theorem run_exact {q : Input} {r : Bool} (found : run q = some r) :
    r = true ↔ Feasible q := by
  obtain ⟨b,made,done⟩ := Option.bind_eq_some_iff.mp found
  exact (run_bank_exact done).trans (Leaves.compile_exact made)

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.Support
