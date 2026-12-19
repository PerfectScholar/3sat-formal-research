import ResidualCNFParityEliminationSupportCyclesNative
import ResidualJointParityComponentsNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Separators

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

namespace Components
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.BinaryPackets.JointComponents
  (scaffold scopes localState rowSupport scope_tag solveDirect solve_direct_exact solve_direct_poly solve_direct_total_of_local_bound)
end Components

set_option maxHeartbeats 2800000
set_option maxRecDepth 8100

def fixed (cut : Edge) (v : Nat) : Bool := v == node cut.1 || v == node cut.2

def value (cut : Edge) (phase : Bool) (v : Nat) : Bool :=
  (v != node cut.1) && (v == node cut.2) && phase

def splice (cut : Edge) (phase : Bool) (a : Nat → Bool) (v : Nat) : Bool :=
  if fixed cut v then value cut phase v else a v

def condition (cut : Edge) (phase : Bool) (e : Eqn) : Eqn :=
  ⟨e.vars.filter (fun v => !(fixed cut v)),e.rhs + ((e.vars.filter (fixed cut)).map (value cut phase)).sum⟩

def grounded (f : ParityCNF) (cut : Edge) (phase : Bool) : State :=
  ((wireBoard (supportEdges f)).map (condition cut phase),labelFrame f)

private theorem split_sum (cut : Edge) (phase : Bool) (a : Nat → Bool) (vs : List Nat) :
    (vs.map (splice cut phase a)).sum =
      ((vs.filter (fun v => !(fixed cut v))).map a).sum +
        ((vs.filter (fixed cut)).map (value cut phase)).sum := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
    cases test : fixed cut v <;>
      simp only [List.filter_cons,List.map_cons,List.sum_cons,splice,test,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,ite_false,ite_true] at ih ⊢ <;>
      rw [ih] <;> ac_rfl

theorem condition_exact (cut : Edge) (phase : Bool) (e : Eqn) (a : Nat → Bool) :
    (condition cut phase e).Holds a ↔ e.Holds (splice cut phase a) := by
  simp only [condition,AffineEquation.Holds,split_sum]
  generalize (((e.vars.filter fun v => !(fixed cut v)).map a).sum) = x
  generalize (((e.vars.filter (fixed cut)).map (value cut phase)).sum) = y
  cases x <;> cases y <;> cases e.rhs <;> decide

theorem frame_off_nodes (f : ParityCNF) {v : Nat} (hv : v ∈ (labelFrame f).vars) :
    ∀ i, v ≠ node i := by
  obtain ⟨r,hr,s,l⟩ := CNF.mem_vars.mp hv
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨⟨w,p⟩,_,same⟩ := List.mem_map.mp l
  have name : port w = v := congrArg Prod.fst same
  subst v
  exact port_ne_node w

private theorem frame_splice (f : ParityCNF) (cut : Edge) (phase : Bool) (a : Nat → Bool) :
    (labelFrame f).eval (splice cut phase a) = (labelFrame f).eval a := by
  apply CNF.eval_congr
  intro v hv
  simp [splice,fixed,frame_off_nodes f hv]

private theorem node_injective : Function.Injective node := by
  intro x y eq
  unfold node at eq
  omega

def admits (f : ParityCNF) (cut : Edge) (phase : Bool) : Prop :=
  ∃ a : Nat → Bool, (labelFrame f).eval a = true ∧
    ∃ p : Potential, (∀ e ∈ supportEdges f, edgeBit p e = a (port (edgeId e))) ∧
      p cut.1 = false ∧ (cut.1 ≠ cut.2 → p cut.2 = phase)

theorem grounded_exact (f : ParityCNF) (cut : Edge) (phase : Bool) :
    Satisfiable (grounded f cut phase) ↔ admits f cut phase := by
  constructor
  · rintro ⟨a,affine,model⟩
    let p : Potential := splice cut phase a ∘ node
    refine ⟨a,model,p,?_,?_,?_⟩
    · intro e he
      have row := affine _ (List.mem_map_of_mem (List.mem_map_of_mem he))
      have same := (wire_holds _ _).mp ((condition_exact cut phase (wire e) a).mp row)
      simpa [p,splice,fixed,port_ne_node] using same
    · simp [p,splice,fixed,value]
    · intro distinct
      have different : node cut.2 ≠ node cut.1 := fun h => distinct (node_injective h).symm
      simp [p,splice,fixed,value,different]
  · rintro ⟨a,model,p,labels,anchor,second⟩
    let b (v : Nat) : Bool := if v % 2 = 0 then p (v/2) else a v
    have readsNode (v : Nat) : b (node v) = p v := by
      have ev : node v % 2 = 0 := by unfold node; omega
      have split : node v / 2 = v := by unfold node; omega
      simp [b,ev,split]
    have readsPort (v : Nat) : b (port v) = a (port v) := by
      have odd : port v % 2 ≠ 0 := by unfold port; omega
      simp [b,odd]
    have kept (v : Nat) : splice cut phase b v = b v := by
      by_cases x : v = node cut.1
      · subst v
        simp [splice,fixed,value,readsNode,anchor]
      · by_cases y : v = node cut.2
        · subst v
          have distinct : cut.1 ≠ cut.2 := fun same => x (congrArg node same.symm)
          simp [splice,fixed,value,x,readsNode,second distinct]
        · simp [splice,fixed,x,y]
    refine ⟨b,?_,?_⟩
    · intro row used
      obtain ⟨unfixed,hu,rfl⟩ := List.mem_map.mp used
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
      apply (condition_exact cut phase (wire e) b).mpr
      apply (wire_holds _ _).mpr
      simpa only [Function.comp_apply,edgeBit,kept,readsNode,readsPort] using labels e he
    · change (labelFrame f).eval b = true
      rw [labelFrame,CNF.eval_relabel] at model ⊢
      have same : b ∘ port = a ∘ port := funext readsPort
      rwa [same]

theorem admits_union {f : ParityCNF} (shape : Shape f) (cut : Edge) :
    (admits f cut false ∨ admits f cut true) ↔ ∃ a, parityEval f a = true := by
  constructor
  · intro h
    have witnesses : ∃ a : Nat → Bool, (labelFrame f).eval a = true ∧ realized (supportEdges f) a := by
      rcases h with ⟨a,ha,p,labels,_,_⟩ | ⟨a,ha,p,labels,_,_⟩ <;> exact ⟨a,ha,p,labels⟩
    obtain ⟨a,ha,realizes⟩ := witnesses
    exact (prepare_sat shape).mp ⟨a,(cycleBoard_exact _ _).mpr realizes,ha⟩
  · intro sat
    obtain ⟨a,cycle,model⟩ := (prepare_sat shape).mpr sat
    obtain ⟨p,aligned⟩ := (cycleBoard_exact _ _).mp cycle
    let q : Potential := fun v => p v ^^ p cut.1
    have stable (e : Edge) : edgeBit q e = edgeBit p e := by
      change ((p e.1 ^^ p cut.1) ^^ (p e.2 ^^ p cut.1)) = (p e.1 ^^ p e.2)
      cases p e.1 <;> cases p e.2 <;> cases p cut.1 <;> rfl
    have anchor : q cut.1 = false := by simp [q]
    have anyPhase : admits f cut (q cut.2) :=
      ⟨a,model,q,fun e he => (stable e).trans (aligned e he),anchor,fun _ => rfl⟩
    cases second : q cut.2
    · exact Or.inl (by simpa only [second] using anyPhase)
    · exact Or.inr (by simpa only [second] using anyPhase)

def merge (lo hi : Option Bool) : Option Bool :=
  if lo == some true || hi == some true then some true
  else if lo == some false && hi == some false then some false else none

theorem merge_exact {lo hi : Option Bool} {P Q : Prop} {b : Bool}
    (left : ∀ a, lo = some a → (a = true ↔ P))
    (right : ∀ a, hi = some a → (a = true ↔ Q))
    (got : merge lo hi = some b) : b = true ↔ P ∨ Q := by
  unfold merge at got
  split at got
  · rename_i yes
    obtain rfl := Option.some.inj got
    have known : P ∨ Q := (Bool.or_eq_true_iff.mp yes).elim
      (fun l => Or.inl ((left true (beq_iff_eq.mp l)).mp rfl))
      (fun h => Or.inr ((right true (beq_iff_eq.mp h)).mp rfl))
    simp [known]
  · split at got
    · rename_i no
      obtain rfl := Option.some.inj got
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp no
      have badLeft := (left false (beq_iff_eq.mp l)).not.mp Bool.false_ne_true
      have badRight := (right false (beq_iff_eq.mp r)).not.mp Bool.false_ne_true
      simp [badLeft,badRight]
    · cases got

theorem merge_total {lo hi : Option Bool} (low : lo.isSome = true) (high : hi.isSome = true) :
    (merge lo hi).isSome = true := by
  obtain ⟨a,rfl⟩ := Option.isSome_iff_exists.mp low
  obtain ⟨b,rfl⟩ := Option.isSome_iff_exists.mp high
  cases a <;> cases b <;> rfl

def inspect (k : Nat) (f : ParityCNF) (cut : Edge) : Option Bool :=
  merge (Components.solveDirect k (grounded f cut false)) (Components.solveDirect k (grounded f cut true))

theorem inspect_exact {k : Nat} {f : ParityCNF} {cut : Edge} {b : Bool}
    (shape : Shape f) (got : inspect k f cut = some b) : b = true ↔ ∃ a, parityEval f a = true := by
  apply (merge_exact (fun _ h => (Components.solve_direct_exact h).trans (grounded_exact f cut false))
    (fun _ h => (Components.solve_direct_exact h).trans (grounded_exact f cut true)) got).trans
  exact admits_union shape cut

theorem inspect_total_of_local_bound {k : Nat} {f : ParityCNF} {cut : Edge} (shape : Shape f)
    (ready : ∀ phase ns, ns ∈ Components.scopes (grounded f cut phase) →
      (Components.localState (grounded f cut phase) ns).1.length ≤ k) :
    (inspect k f cut).isSome = true :=
  merge_total (Components.solve_direct_total_of_local_bound (ready false) (frame_width shape))
    (Components.solve_direct_total_of_local_bound (ready true) (frame_width shape))

def sites (f : ParityCNF) : List Nat :=
  ((supportEdges f).flatMap (fun e => [e.1,e.2])).dedup

def cuts (f : ParityCNF) : List Edge :=
  (sites f).flatMap fun u => (sites f).map (u, ·)

theorem cuts_count (f : ParityCNF) : (cuts f).length = (sites f).length ^ 2 := by
  simp [cuts,List.length_flatMap,List.map_const',List.sum_replicate,Nat.pow_two]

def search (k : Nat) (f : ParityCNF) : Option Bool :=
  (cuts f).findSome? (inspect k f)

def run (k : Nat) (f : ParityCNF) : Option Bool :=
  if shapeCheck f then (search k f).orElse (fun _ => Cycles.run k f) else none

theorem search_of_inspect {k : Nat} {f : ParityCNF} {cut : Edge}
    (used : cut ∈ cuts f) (ready : (inspect k f cut).isSome = true) : (search k f).isSome = true := by
  cases result : search k f with
  | some b => rfl
  | none =>
    have missing := List.findSome?_eq_none_iff.mp result cut used
    simp [missing] at ready

theorem search_exact {k : Nat} {f : ParityCNF} {b : Bool}
    (shape : Shape f) (got : search k f = some b) : b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨front,cut,rest,_,hit,_⟩ := List.findSome?_eq_some_iff.mp got
  exact inspect_exact shape hit

theorem run_exact {k : Nat} {f : ParityCNF} {b : Bool} (got : run k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  unfold run at got
  split at got
  · rename_i checked
    cases answer : search k f with
    | none => exact Cycles.run_exact (by simpa [answer] using got)
    | some old =>
      have same : old = b := by simpa [answer] using got
      subst b
      exact search_exact ((shapeCheck_exact f).mp checked) answer
  · cases got

theorem run_covers_cut {k : Nat} {f : ParityCNF} {cut : Edge}
    (shape : Shape f) (used : cut ∈ cuts f) (ready : (inspect k f cut).isSome = true) :
    (run k f).isSome = true := by
  obtain ⟨b,found⟩ := Option.isSome_iff_exists.mp (search_of_inspect used ready)
  simp [run,(shapeCheck_exact f).mpr shape,found]

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Separators
