import ResidualNAEQuadraticTwoSumForestPlan

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest

open TernaryProfile (Spin)
open DensePairs.SoftLock.PairBand (endpoints)
open Iteration (Feasible)

set_option maxHeartbeats 1550000

abbrev Program := List (Option Key)
abbrev Frame := (Key × List Key) × RootMenus
abbrev Stack := Option (List Frame)
abbrev Config := (List Coupling × Layout) × List Coord

def Plan.program : Plan → Program
  | .atom p => [some p]
  | .attach a b => a.program++b.program++[none]

def Plan.frame (a : Plan) (cfg : Config) : Frame :=
  ((a.root,a.keys),compile cfg.1.1 cfg.1.2 cfg.2 a)

def apart (es : List Coupling) (l : Layout) (a b : Key × List Key) : Bool :=
  a.2.all fun p => b.2.all fun q => ((p == a.1) && (q == b.1)) || (bias es p q == rate l p q)

def atom (cfg : Config) (p : Key) : Frame :=
  ((p,[p]),initial cfg.1.2 p (price cfg.1.1 cfg.1.2 p))

def weld (cfg : Config) (a b : Frame) : Frame :=
  ((a.1.1,a.1.2++b.1.2),fuse cfg.2 (Chain.edgeCorrection cfg.1.1 cfg.1.2 a.1.1 b.1.1) a.2 b.2)

def collapse (cfg : Config) : List Frame → Stack
  | b::a::as => if apart cfg.1.1 cfg.1.2 a.1 b.1 then some (weld cfg a b::as) else none
  | _ => none

def advance (cfg : Config) (current : Stack) (cmd : Option Key) : Stack :=
  current.bind fun st => cmd.elim (collapse cfg st) (fun p => some (atom cfg p::st))

def run (cfg : Config) (prog : Program) : Stack :=
  prog.foldl (advance cfg) (some [])

private theorem run_plan (cfg : Config) (a : Plan) (st : List Frame)
    (good : Fits cfg.1.1 cfg.1.2 a) :
    a.program.foldl (advance cfg) (some st) = some (a.frame cfg::st) := by
  induction a generalizing st with
  | atom => rfl
  | attach a b ha hb =>
    obtain ⟨cross,goodA,goodB⟩ := good
    have allowed : apart cfg.1.1 cfg.1.2 (a.frame cfg).1 (b.frame cfg).1 = true :=
      (cross_iff ..).mpr cross
    simp only [Plan.program,List.foldl_append,ha st goodA,hb (a.frame cfg::st) goodB,List.foldl_cons,List.foldl_nil]
    simp only [advance,Option.bind_some,Option.elim_none,collapse,allowed,ite_true]
    rfl

theorem run_accepts (es : List Coupling) (l : Layout) (a : Plan) (good : Fits es l a) :
    run ((es,l),grid a.program.length) a.program = some [a.frame ((es,l),grid a.program.length)] :=
  run_plan _ a [] good

def Realized (cfg : Config) (c : Frame) : Prop := ∃ a : Plan, a.frame cfg = c ∧ Fits cfg.1.1 cfg.1.2 a

private theorem preserved (cfg : Config) (cmd : Option Key) (st : List Frame)
    (ok : ∀ c ∈ st, Realized cfg c) {next : List Frame}
    (h : advance cfg (some st) cmd = some next) : ∀ c ∈ next, Realized cfg c := by
  cases cmd with
  | some p =>
    obtain rfl : atom cfg p::st = next := Option.some.inj h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hs
    · exact ⟨.atom p,rfl,True.intro⟩
    · exact ok c hs
  | none =>
    cases st with
    | nil => cases h
    | cons b st =>
      cases st with
      | nil => cases h
      | cons a st =>
        change (if apart cfg.1.1 cfg.1.2 a.1 b.1 then some (weld cfg a b::st) else none) = some next at h
        split at h
        next allowed =>
          obtain rfl : weld cfg a b::st = next := Option.some.inj h
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hs
          · obtain ⟨x,rfl,xa⟩ := ok a (by simp)
            obtain ⟨y,rfl,yb⟩ := ok b (by simp)
            exact ⟨.attach x y,rfl,(cross_iff ..).mp allowed,xa,yb⟩
          · exact ok c (by simp [hs])
        next => cases h

theorem run_realized {cfg : Config} {code : Program} {st : List Frame} (h : run cfg code = some st) :
    ∀ c ∈ st, Realized cfg c := by
  have invariant (xs : Program) (old : Stack) (ok : ∀ os, old = some os → ∀ c ∈ os, Realized cfg c)
      {st : List Frame} (h : xs.foldl (advance cfg) old = some st) : ∀ c ∈ st, Realized cfg c := by
    induction xs generalizing old with
    | nil => exact ok st h
    | cons cmd xs ih =>
      apply ih (advance cfg old cmd) ?_ h
      intro os hs
      cases old with
      | none => cases hs
      | some cs => exact preserved cfg cmd cs (ok cs rfl) hs
  apply invariant code (some []) ?_ h
  intro os eq
  obtain rfl : [] = os := Option.some.inj eq
  simp

theorem run_vertices {cfg : Config} {code : Program} {st : List Frame} (h : run cfg code = some st) :
    (st.flatMap fun c => c.1.2).length ≤ code.length := by
  have step (cmd : Option Key) (old new : List Frame) (hit : advance cfg (some old) cmd = some new) :
      (new.flatMap fun c => c.1.2).length ≤ (old.flatMap fun c => c.1.2).length+1 := by
    cases cmd with
    | some p =>
      obtain rfl : atom cfg p::old = new := Option.some.inj hit
      simp [atom]
    | none =>
      cases old with
      | nil => cases hit
      | cons b old =>
        cases old with
        | nil => cases hit
        | cons a old =>
          change (if apart cfg.1.1 cfg.1.2 a.1 b.1 then some (weld cfg a b::old) else none) = some new at hit
          split at hit
          next =>
            obtain rfl : weld cfg a b::old = new := Option.some.inj hit
            simp only [List.flatMap_cons,List.length_append,weld]
            omega
          next => cases hit
  have bound (xs : Program) (old : Stack) (m : Nat)
      (inv : ∀ os, old = some os → (os.flatMap fun c => c.1.2).length ≤ m) {st : List Frame}
      (hit : xs.foldl (advance cfg) old = some st) : (st.flatMap fun c => c.1.2).length ≤ m+xs.length := by
    induction xs generalizing old m with
    | nil => simpa only [List.length_nil,Nat.add_zero] using inv st hit
    | cons cmd xs ih =>
      have go := ih (advance cfg old cmd) (m+1) (fun os hs => by
        cases old with
        | none => cases hs
        | some cs => exact (step cmd cs os hs).trans (Nat.succ_le_succ (inv cs rfl))) hit
      simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1 xs.length] using go
  simpa using bound code (some []) 0 (by intro os eq; obtain rfl : [] = os := Option.some.inj eq; rfl) h

def reaches (l : Layout) (m : RootMenus) (t : Int) : Bool :=
  alphabet.any fun s => (read m s).any fun o => decide (core l o.1+o.2 ≤ t)

private theorem as_energy {es : List Coupling} {l : Layout} {a : Plan}
    (ok : Fits es l a) (nd : a.keys.Nodup) (z : Key → Spin) (x : Nat → Bool)
    (readout : ∀ p ∈ a.keys, TernaryProfile.signed (z p) = difference x p) :
    core l (totals l z a.keys)+value es l z a = defectEnergy es a.keys x := by
  rw [value_parts ok nd z,Cycle.energy_parts]
  unfold defectEnergy pairSum
  have unary : (a.keys.map fun p => penalty es p*(TernaryProfile.signed (z p))^2) =
      a.keys.map (fun p => -2*lock es p*(difference x p)^2) :=
    List.map_congr_left (fun p hp => by rw [readout p hp]; rfl)
  have links : ((pairs a.keys).map fun pq => 2*bias es pq.1 pq.2*TernaryProfile.signed (z pq.1)*
        TernaryProfile.signed (z pq.2)) =
      (pairs a.keys).map (fun pq => 2*bias es pq.1 pq.2*difference x pq.1*difference x pq.2) :=
    List.map_congr_left (fun pq h => by rw [readout _ (pair_members h).1,readout _ (pair_members h).2])
  rw [unary,links]

theorem reaches_exact {es : List Coupling} {l : Layout} {a : Plan} {n : Nat} {t : Int}
    (nd : (endpoints a.keys).Nodup) (ok : Fits es l a) (cap : a.keys.length ≤ n) :
    reaches l (compile es l (grid n) a) t = true ↔ ∃ x, defectEnergy es a.keys x ≤ t := by
  have ndKey := roster_nodup nd
  constructor
  · intro h
    obtain ⟨s,_,hr⟩ := List.any_eq_true.mp h
    obtain ⟨o,ho,limit⟩ := List.any_eq_true.mp hr
    obtain ⟨z,_,move,paid⟩ := compile_attained ndKey ho
    let jobs := a.keys.map fun p => (p,z p)
    have clean : (endpoints (jobs.map Prod.fst)).Nodup := by
      simpa [jobs,List.map_map,Function.comp_def] using nd
    let witness := ExceptionSet.Joint.override jobs (fun _ => false)
    have actual (p : Key) (hp : p ∈ a.keys) : TernaryProfile.signed (z p) = difference witness p :=
      (ExceptionSet.Joint.override_read clean (List.mem_map_of_mem hp) _).symm
    refine ⟨witness,?_⟩
    rw [← as_energy ok ndKey z witness actual,move,paid]
    exact of_decide_eq_true limit
  · rintro ⟨x,h⟩
    let z := fun p => TernaryProfile.toSpin (difference x p)
    have actual (p : Key) (_ : p ∈ a.keys) : TernaryProfile.signed (z p) = difference x p := by
      rcases difference_values x p with eq | eq | eq <;> norm_num [z,TernaryProfile.toSpin,TernaryProfile.signed,eq]
    have cutoff := as_energy ok ndKey z x actual
    obtain ⟨v,hit,price⟩ := compile_dominates (es := es) (l := l) ndKey cap z
    have lower : core l (totals l z a.keys)+v ≤ t := by omega
    exact List.any_eq_true.mpr ⟨z a.root,Chain.alphabet_mem _,List.any_eq_true.mpr ⟨_,hit,decide_eq_true lower⟩⟩

def finish (l : Layout) (ps : List Key) (t : Int) : Stack → Option Bool
  | some [c] => if c.1.2 == ps then some (reaches l c.2 t) else none
  | _ => none

def solve (es : List Coupling) (l : Layout) (ps : List Key) (code : Program) (t : Int) : Option Bool :=
  finish l ps t (run ((es,l),grid code.length) code)

theorem solve_exact {es : List Coupling} {l : Layout} {ps : List Key} {code : Program} {t : Int} {o : Bool}
    (nd : (endpoints ps).Nodup) (answer : solve es l ps code t = some o) :
    o = true ↔ ∃ x, defectEnergy es ps x ≤ t := by
  let cfg : Config := ((es,l),grid code.length)
  change finish l ps t (run cfg code) = some o at answer
  cases hs : run cfg code with
  | none => simp [hs,finish] at answer
  | some st =>
    cases st with
    | nil => simp [hs,finish] at answer
    | cons c tail =>
      cases tail with
      | cons d ds => simp [hs,finish] at answer
      | nil =>
        obtain ⟨a,rfl,cert⟩ := run_realized hs c List.mem_cons_self
        have cap : a.keys.length ≤ code.length := by simpa [Plan.frame] using run_vertices hs
        rw [hs] at answer
        change (if a.keys == ps then some (reaches l (compile es l (grid code.length) a) t) else none) = some o at answer
        split at answer
        next h =>
          have eq : a.keys = ps := beq_iff_eq.mp h
          have hnd : (endpoints a.keys).Nodup := eq ▸ nd
          obtain rfl := Option.some.inj answer
          rw [← eq]
          exact reaches_exact hnd cert cap
        next => cases answer

theorem solve_complete {es : List Coupling} {l : Layout} {a : Plan} (cert : Fits es l a) (t : Int) :
    ∃ o, solve es l a.keys a.program t = some o := by
  unfold solve
  rw [run_accepts es l a cert]
  exact ⟨reaches l (compile es l (grid a.program.length) a) t,by simp [finish,Plan.frame]⟩

def recognizePlan (l : Layout) (a : Plan) (e : Energy) : Option Energy :=
  let c := Budget.normalize e
  if solve c.2 l a.keys a.program (-1) == some false then validateWith (fun _ _ => true) c a.keys else none

theorem recognize_plan_exact {l : Layout} {a : Plan} {e q : Energy}
    (h : recognizePlan l a e = some q) : Feasible q ↔ Feasible e := by
  let c := Budget.normalize e
  let guard (es : List Coupling) (_ : List Key) : Bool := solve es l a.keys a.program (-1) == some false
  have asCheck : recognizePlan l a e = validateWith guard c a.keys := by
    change (if guard c.2 a.keys then validateWith (fun _ _ => true) c a.keys else none) = _
    by_cases valid : guard c.2 a.keys = true <;> simp [validateWith,valid]
  rw [asCheck] at h
  have exact := validate_with_exact (check := guard) (ps := a.keys) (e := c) (q := q)
    (fun nd safe x => by
      have no := (solve_exact nd (beq_iff_eq.mp safe)).mpr
      by_contra bad
      exact Bool.false_ne_true (no ⟨x,by omega⟩))
    (Fixed.normalize_canonical e) h
  exact exact.trans (Budget.normalize_feasible e)

#print axioms run_accepts
#print axioms run_realized
#print axioms run_vertices
#print axioms reaches_exact
#print axioms solve_exact
#print axioms solve_complete
#print axioms recognize_plan_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Forest
