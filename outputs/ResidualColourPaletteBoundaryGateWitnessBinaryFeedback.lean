import ResidualColourPaletteBoundaryGateWitnessConditionalBinaryNative

/-! Feed a pinned implication back as one clause of a fixed catalogue. Each
round shares one conditional table per source literal across its catalogue row. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle build precedes vertices)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)
open CanonicalResidual.BinaryTorsoPath.Mixed (orElse_sound)

set_option maxRecDepth 7800
set_option maxHeartbeats 2400000

abbrev Edge := Lit × Lit
abbrev Pending := List Edge
abbrev Tables := List (Lit × Oracle)

def catalogue (f : CNF Nat) : Pending :=
  let ls := vertices f
  ls.flatMap fun x => ls.map (fun t => (x,t))

def learnedRow (e : Edge) : Clause Nat := [e.1.negate,e.2]

def learned (p : CNF Nat × Pending) : CNF Nat :=
  ((catalogue p.1).filter fun e => !p.2.contains e).map learnedRow

def background (p : CNF Nat × Pending) : CNF Nat := thinPart p.1 ++ learned p

def input (p : CNF Nat × Pending) : Input :=
  let b := background p
  ((b,build b),p.1)

def terminalTable (q : Query) : Oracle := overlay q (finalRows q)

def tables (i : Input) : Tables :=
  (vertices i.2).map fun x => (x,terminalTable (i,x))

def certified (a : Tables × Edge) : Bool :=
  a.1.any fun r => (r.1 == a.2.1) && precedes r.2 a.2.2.negate a.2.2

def step (f : CNF Nat) (pending : Pending) : Pending :=
  let bank := tables (input (f,pending))
  pending.filter fun e => !certified (bank,e)

def close (f : CNF Nat) : Pending :=
  let pool := catalogue f
  (step f)^[pool.length] pool

abbrev State := Pending × Bool

def advance (f : CNF Nat) (s : State) : State :=
  if s.2 then s else
    let next := step f s.1
    (next,next == s.1)

def fastClose (f : CNF Nat) : Pending :=
  let pool := catalogue f
  ((advance f)^[pool.length] (pool,false)).1

def snapshot (f : CNF Nat) : CNF Nat := background (f,fastClose f)

def solve (f : CNF Nat) : Option Bool :=
  let p := input (f,fastClose f)
  if p.1.2.1 then some false else solveInput p

def run (f : CNF Nat) : Option Bool :=
  (ConditionalBinary.run f).orElse fun _ => solve f

theorem catalogue_exact {f : CNF Nat} {e : Edge} :
    e ∈ catalogue f ↔ e.1 ∈ vertices f ∧ e.2 ∈ vertices f := by
  constructor
  · intro h
    obtain ⟨x,hx,row⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp row
    exact ⟨(congrArg Prod.fst eq) ▸ hx,(congrArg Prod.snd eq) ▸ ht⟩
  · rcases e with ⟨x,t⟩
    rintro ⟨hx,ht⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map_of_mem ht⟩

theorem learned_exact {f : CNF Nat} {pending : Pending} {r : Clause Nat} :
    r ∈ learned (f,pending) ↔ ∃ e ∈ catalogue f,e ∉ pending ∧ learnedRow e = r := by
  have absence (e : Edge) : (pending.contains e ≠ true) ↔ e ∉ pending :=
    not_congr List.contains_iff_mem
  simp only [learned,List.mem_map,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff,
    absence,and_assoc]

theorem background_binary (p : CNF Nat × Pending) : Binary (background p) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact thinPart_binary _ _ h
  · obtain ⟨e,_,_,rfl⟩ := learned_exact.mp h
    exact le_rfl

theorem certified_exact {i : Input} {e : Edge} :
    certified (tables i,e) = true ↔ e.1 ∈ vertices i.2 ∧ forced (i,e.1) e.2 = true := by
  constructor
  · intro h
    obtain ⟨⟨x,t⟩,used,pass⟩ := List.any_eq_true.mp h
    obtain ⟨same,holds⟩ := Bool.and_eq_true_iff.mp pass
    obtain ⟨y,hy,id⟩ := List.mem_map.mp used
    have hxy : y = x := congrArg Prod.fst id
    have hx : x = e.1 := beq_iff_eq.mp same
    have ht : terminalTable (i,y) = t := congrArg Prod.snd id
    rw [← ht, hxy, hx] at holds
    exact ⟨(hxy.trans hx) ▸ hy,holds⟩
  · rintro ⟨live,proof⟩
    apply List.any_eq_true.mpr
    exact ⟨(e.1,terminalTable (i,e.1)),List.mem_map_of_mem live,
      Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,proof⟩⟩

theorem certification_sound {f : CNF Nat} {pending : Pending} {a : Nat → Bool} {e : Edge}
    (full : f.eval a = true) (back : (background (f,pending)).eval a = true)
    (yes : certified (tables (input (f,pending)),e) = true) : (learnedRow e).eval a = true := by
  have force := forced_sound (background_binary (f,pending)) (certified_exact.mp yes).2
  change ImpliesUnder (background (f,pending)) f e.1 e.2 at force
  by_cases x : a e.1.1 = e.1.2
  · have t := force a back full x
    simp [learnedRow,Clause.eval_cons,Literal.eval,t]
  · have nx := (holds_negate a e.1).mpr x
    simp [learnedRow,Clause.eval_cons,Literal.eval,nx]

theorem step_sublist (f : CNF Nat) (pending : Pending) : (step f pending).Sublist pending :=
  List.filter_sublist

theorem iterate_sublist (f : CNF Nat) (pending : Pending) (i : Nat) :
    ((step f)^[i] pending).Sublist pending := by
  induction i with
  | zero => exact .refl _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (step_sublist _ _).trans ih

theorem advance_exact (f : CNF Nat) (pool : Pending) (i : Nat) :
    let s := (advance f)^[i] (pool,false)
    s.1 = (step f)^[i] pool ∧ (s.2 = true → step f s.1 = s.1) := by
  induction i with
  | zero => exact ⟨rfl,fun h => by cases h⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    let s := (advance f)^[i] (pool,false)
    change (advance f s).1 = step f ((step f)^[i] pool) ∧
      ((advance f s).2 = true → step f (advance f s).1 = (advance f s).1)
    have tag : s.1 = (step f)^[i] pool ∧ (s.2 = true → step f s.1 = s.1) := ih
    by_cases done : s.2 = true
    · rw [advance,ite_eq_left done,← tag.1]
      exact ⟨(tag.2 done).symm,fun _ => tag.2 done⟩
    · rw [advance,ite_eq_right done,← tag.1]
      refine ⟨rfl,fun h => ?_⟩
      have eq : step f s.1 = s.1 := beq_iff_eq.mp h
      change step f (step f s.1) = step f s.1
      rw [eq,eq]

theorem fastClose_exact (f : CNF Nat) : fastClose f = close f :=
  (advance_exact f (catalogue f) (catalogue f).length).1

theorem close_fixed (f : CNF Nat) : step f (close f) = close f := by
  have drop {pool : Pending} (h : step f pool ≠ pool) : (step f pool).length < pool.length := by
    have sub := step_sublist f pool
    by_contra! eq
    exact h (sub.eq_of_length (Nat.le_antisymm sub.length_le eq))
  have bounded (i : Nat) (pool : Pending) (fuel : pool.length ≤ i) :
      step f ((step f)^[i] pool) = (step f)^[i] pool := by
    induction i generalizing pool with
    | zero =>
      change step f pool = pool
      by_contra h
      have less := drop h
      omega
    | succ i ih =>
      by_cases stable : step f pool = pool
      · simpa only [Function.iterate_fixed stable] using stable
      · rw [Function.iterate_succ_apply]
        exact ih (step f pool) (by have less := drop stable; omega)
  exact bounded _ _ le_rfl

theorem close_certified {f : CNF Nat} {e : Edge}
    (live : e ∈ catalogue f)
    (yes : certified (tables (input (f,close f)),e) = true) : learnedRow e ∈ learned (f,close f) := by
  refine learned_exact.mpr ⟨e,live,?_,rfl⟩
  intro pending
  rw [← close_fixed f] at pending
  have kept := (List.mem_filter.mp pending).2
  simp only [Bool.not_eq_true',yes,Bool.true_eq_false] at kept

theorem snapshot_contains_first {f : CNF Nat} {e : Edge} (live : e ∈ catalogue f)
    (yes : certified (tables (input (f,catalogue f)),e) = true) : learnedRow e ∈ snapshot f := by
  have notEmpty : 0 < (catalogue f).length :=
    List.length_pos_iff.mpr (fun h => by rw [h] at live; exact List.not_mem_nil live)
  have afterFirst := iterate_sublist f (step f (catalogue f)) ((catalogue f).length - 1)
  have within : (close f).Sublist (step f (catalogue f)) := by
    change ((step f)^[(catalogue f).length] (catalogue f)).Sublist _
    have succ : (catalogue f).length = (catalogue f).length - 1 + 1 := by omega
    conv_lhs => rw [succ,Function.iterate_succ_apply]
    exact afterFirst
  change learnedRow e ∈ background (f,fastClose f)
  rw [fastClose_exact]
  apply List.mem_append_right _
  refine learned_exact.mpr ⟨e,live,?_,rfl⟩
  intro left
  have held := (List.mem_filter.mp (within.subset left)).2
  simp only [Bool.not_eq_true',yes,Bool.true_eq_false] at held

theorem step_sound {f : CNF Nat} {pending : Pending} {a : Nat → Bool}
    (model : f.eval a = true) (old : (background (f,pending)).eval a = true) :
    (background (f,step f pending)).eval a = true := by
  simp only [background,CNF.eval_append,Bool.and_eq_true]
  refine ⟨thinPart_eval model,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r h
  obtain ⟨e,inCatalog,fresh,rfl⟩ := learned_exact.mp h
  by_cases was : e ∈ pending
  · have yes : certified (tables (input (f,pending)),e) = true := by
      by_contra n
      have kept : e ∈ step f pending := List.mem_filter.mpr ⟨was,by
        simp [Bool.eq_false_iff.mpr n]⟩
      exact fresh kept
    exact certification_sound model old yes
  · have row : learnedRow e ∈ background (f,pending) :=
      List.mem_append_right _ (learned_exact.mpr ⟨e,inCatalog,was,rfl⟩)
    exact (CNF.eval_eq_true_iff ..).mp old _ row

theorem snapshot_sound {f : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (snapshot f).eval a = true := by
  rw [snapshot,fastClose_exact]
  have each (i : Nat) : (background (f,(step f)^[i] (catalogue f))).eval a = true := by
    induction i with
    | zero =>
      have learnedNil : learned (f,catalogue f) = [] := List.eq_nil_iff_forall_not_mem.mpr fun r h => by
        obtain ⟨e,h,N,_⟩ := learned_exact.mp h
        exact N h
      change (background (f,catalogue f)).eval a = true
      simp [background,learnedNil,thinPart_eval model]
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact step_sound model ih
  exact each _

theorem snapshot_exact (f : CNF Nat) (a : Nat → Bool) :
    (snapshot f ++ f).eval a = true ↔ f.eval a = true := by
  rw [CNF.eval_append,Bool.and_eq_true]
  exact ⟨And.right,fun model => ⟨snapshot_sound model,model⟩⟩

theorem solve_exact {f : CNF Nat} {v : Bool} (hit : solve f = some v) :
    v = true ↔ f.Satisfiable := by
  have thin : Binary (snapshot f) := background_binary (f,fastClose f)
  change (if (build (snapshot f)).1 then some false
    else solveInput ((snapshot f,build (snapshot f)),f)) = some v at hit
  by_cases bad : (build (snapshot f)).1 = true
  · have no : ¬ (snapshot f).Satisfiable := GuardImplicationTable.conflict_exact thin |>.mp bad
    have badF : ¬ f.Satisfiable := fun ⟨a,m⟩ => no ⟨a,snapshot_sound m⟩
    have decided : false = v := Option.some.inj (by simpa only [bad,ite_true] using hit)
    rw [← decided]
    exact iff_of_false (by decide) badF
  · have reached : solveInput ((snapshot f,build (snapshot f)),f) = some v := by
      rwa [ite_eq_right bad] at hit
    refine (solveInput_exact thin reached).trans ?_
    exact ⟨fun ⟨a,m⟩ => ⟨a,(snapshot_exact f a).mp m⟩,
      fun ⟨a,m⟩ => ⟨a,(snapshot_exact f a).mpr m⟩⟩

theorem solve_of_background_conflict {f : CNF Nat} (no : ¬ (snapshot f).Satisfiable) :
    solve f = some false := by
  have bad : (build (snapshot f)).1 = true :=
    (GuardImplicationTable.conflict_exact (background_binary (f,fastClose f))).mpr no
  change (if (build (snapshot f)).1 then some false
    else solveInput ((snapshot f,build (snapshot f)),f)) = some false
  rw [ite_eq_left bad]

theorem run_exact {f : CNF Nat} {v : Bool} (hit : run f = some v) : v = true ↔ f.Satisfiable :=
  orElse_sound (fun _ seen => ConditionalBinary.run_exact seen) (fun _ seen => solve_exact seen) hit

theorem preserves_previous_answer {f : CNF Nat} {a : Bool} (hit : ConditionalBinary.run f = some a) :
    run f = some a := by
  simp [run,hit]

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned.ConditionalBinary.Feedback
