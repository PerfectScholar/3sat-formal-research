import ResidualAffineTwoDirectionsNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoNative

/-! Certify local repairs on one projected affine board, and combine their clause deletions. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin
open AffineRows (Equations)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows mem_local)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (regions)

abbrev Support := BlockRepair.Support

def expose (s : State) : State := AffineAbsorption.project (s,[])

theorem expose_sat (s : State) : Satisfiable (expose s) ↔ Satisfiable s := by
  let hidden := AffineAbsorption.hidden (s,[])
  have free (v : Nat) (used : v ∈ s.2.vars) : v ∉ hidden := by
    simp [hidden,AffineAbsorption.hidden,used]
  change Satisfiable (AffineRows.project s.1 hidden,s.2) ↔ Satisfiable s
  constructor
  · rintro ⟨a,visible,model⟩
    obtain ⟨b,agrees,source⟩ := (AffineRows.project_exact _ _ _).mp visible
    exact ⟨b,source,(CNF.eval_congr (fun v used => agrees v (free v used))).trans model⟩
  · rintro ⟨a,source,model⟩
    exact ⟨a,(AffineRows.project_exact _ _ _).mpr ⟨a,fun _ _ => rfl,source⟩,model⟩

def Repair (g : Equations) (f : CNF Nat) (ns : Support) : Prop :=
  ∀ a, g.Holds a → ∃ b, g.Holds b ∧ (BlockRepair.inside ns f).eval b = true ∧
    ∀ v ∉ ns,b v = a v

private theorem touched_iff (ns : Support) (r : Clause Nat) :
    BlockRepair.touched ns r = true ↔ ∃ l ∈ r, l.1 ∈ ns := by
  simp [BlockRepair.touched,List.any_eq_true]

private theorem not_contained {ns : Support} {v : Nat} (no : v ∉ ns) : ns.contains v = false :=
  Bool.eq_false_iff.mpr (fun yes => no (List.contains_iff_mem.mp yes))

private theorem moved_agrees (ns : Support) (a : Nat → Bool) (v : Nat) (no : v ∉ ns) :
    BlockRepair.shift ns a v = a v := by
  change ns.contains v + a v = a v
  rw [not_contained no]
  cases a v <;> decide

theorem single_repair {g : Equations} {f : CNF Nat} {ns : Support} (ready : BlockRepair.ready g f ns = true) :
    Repair g f ns := by
  intro a base
  have flags := Bool.and_eq_true_iff.mp ready
  have h := (Bool.and_eq_true_iff.mp flags.1).2
  rcases (BlockRepair.covers_exact ..).mp flags.2 a base with direct | changed
  · exact ⟨a,base,direct,fun _ _ => rfl⟩
  · exact ⟨BlockRepair.shift ns a,BlockRepair.shift_model base h,changed,moved_agrees ns a⟩

theorem double_repair {g : Equations} {f : CNF Nat} {p : TwoDirections.Move} (ready : TwoDirections.ready g f p = true) :
    Repair g f (p.1 ++ p.2) := by
  have same : BlockRepair.inside (p.1 ++ p.2) f = TwoDirections.inside p f := by
    apply List.filter_congr
    intro r _
    apply Bool.eq_iff_iff.mpr
    simp only [TwoDirections.toggle,Bool.or_eq_true,touched_iff,List.mem_append]
    constructor
    · rintro ⟨l,hl,h | h⟩
      · exact .inl ⟨l,hl,h⟩
      · exact .inr ⟨l,hl,h⟩
    · rintro (⟨l,hl,h⟩ | ⟨l,hl,h⟩)
      · exact ⟨l,hl,.inl h⟩
      · exact ⟨l,hl,.inr h⟩
  intro a base
  cases hit : TwoDirections.pivot p f.distinctVars with
  | none => simp [TwoDirections.ready,hit] at ready
  | some vw =>
    simp only [TwoDirections.ready,hit,Option.elim_some,TwoDirections.confirmed,Bool.and_eq_true] at ready
    have h1 := ready.1.1.2
    have h2 := ready.1.2
    have cover := (TwoDirections.covers_exact ..).mp ready.2
    obtain ⟨bits,ok⟩ := (TwoDirections.pinned_suffices (TwoDirections.pivot_exact hit).2.2 h1 h2).mp cover a base
    refine ⟨TwoDirections.move p bits a,TwoDirections.homogeneous_move base h1 h2 bits,same.symm ▸ ok,?_⟩
    intro v hv
    have c1 : p.1.contains v = false := not_contained (fun seen => hv (List.mem_append_left _ seen))
    have c2 : p.2.contains v = false := not_contained (fun seen => hv (List.mem_append_right _ seen))
    change (bits.1 && p.1.contains v) + (bits.2 && p.2.contains v) + a v = a v
    rw [c1,c2,Bool.and_false,Bool.and_false]
    cases a v <;> decide

theorem repair_union {g : Equations} {f : CNF Nat} {ns ms : Support}
    (h₁ : Repair g f ns) (h₂ : Repair g f ms) : Repair g f (ns ++ ms) := by
  intro a base
  obtain ⟨b,first,rows₁,fixed₁⟩ := h₁ a base
  obtain ⟨c,second,rows₂,fixed₂⟩ := h₂ b first
  refine ⟨c,second,(CNF.eval_eq_true_iff ..).mpr ?_,fun v outside => ?_⟩
  · intro r used
    obtain ⟨hr,hit⟩ := List.mem_filter.mp used
    by_cases hit₂ : BlockRepair.touched ms r = true
    · exact (CNF.eval_eq_true_iff ..).mp rows₂ r (List.mem_filter.mpr ⟨hr,hit₂⟩)
    · have reads (l : Literal Nat) (hl : l ∈ r) : l.1 ∉ ms :=
        fun seen => hit₂ ((touched_iff ..).mpr ⟨l,hl,seen⟩)
      have hit₁ : BlockRepair.touched ns r = true := by
        obtain ⟨l,hl,live⟩ := (touched_iff ..).mp hit
        exact (touched_iff ..).mpr ⟨l,hl,(List.mem_append.mp live).resolve_right (reads l hl)⟩
      exact (Clause.eval_congr (fun l hl => fixed₂ l.1 (reads l hl))).trans
        ((CNF.eval_eq_true_iff ..).mp rows₁ r (List.mem_filter.mpr ⟨hr,hit₁⟩))
  · exact (fixed₂ v (fun h => outside (List.mem_append_right _ h))).trans
      (fixed₁ v (fun h => outside (List.mem_append_left _ h)))

theorem repair_family {g : Equations} {f : CNF Nat} (moves : List Support)
    (passed : ∀ ns ∈ moves, Repair g f ns) : Repair g f moves.flatten := by
  induction moves with
  | nil =>
    intro a base
    refine ⟨a,base,(CNF.eval_eq_true_iff ..).mpr ?_,fun _ _ => rfl⟩
    intro r used
    obtain ⟨_,_,impossible⟩ := (touched_iff ..).mp (List.mem_filter.mp used).2
    exact (List.not_mem_nil impossible).elim
  | cons ns more ih =>
    exact repair_union (passed ns List.mem_cons_self) (ih (fun x hx => passed x (List.mem_cons_of_mem _ hx)))

theorem erase_sat {g : Equations} {f : CNF Nat} {ns : Support} (plan : Repair g f ns) :
    Satisfiable (g,BlockRepair.outside ns f) ↔ Satisfiable (g,f) := by
  constructor
  · rintro ⟨a,base,rest⟩
    obtain ⟨b,good,inside,fixed⟩ := plan a base
    refine ⟨b,good,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    cases hit : BlockRepair.touched ns r
    · have absent (l : Literal Nat) (seen : l ∈ r) : l.1 ∉ ns := fun h => by
        have yes := (touched_iff ..).mpr ⟨l,seen,h⟩
        rw [hit] at yes
        contradiction
      exact (Clause.eval_congr (fun l seen => fixed _ (absent l seen))).trans
        ((CNF.eval_eq_true_iff ..).mp rest r (List.mem_filter.mpr ⟨hr,by simp [hit]⟩))
    · exact (CNF.eval_eq_true_iff ..).mp inside r (List.mem_filter.mpr ⟨hr,hit⟩)
  · rintro ⟨a,base,model⟩
    exact ⟨a,base,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1⟩

def response (g : Equations) (f : CNF Nat) : Option Support :=
  (BlockRepair.select g f).orElse fun _ => (TwoDirections.select g f).map fun p => p.1 ++ p.2

def regional (s : State) (ns : Support) : Option Support :=
  (response s.1 (localRows s.2 ns)).filter fun moves => moves.all ns.contains

def bank (s : State) : List Support := (regions s.2).filterMap (regional s)

def step (g : Equations) (f : CNF Nat) : CNF Nat :=
  BlockRepair.outside (bank (g,f)).flatten f

def close (s : State) : CNF Nat := (step s.1)^[s.2.length] s.2

theorem response_exact {g : Equations} {f : CNF Nat} {ns : Support} (hit : response g f = some ns) :
    Repair g f ns := by
  cases single : BlockRepair.select g f with
  | some a =>
    obtain rfl : a = ns := Option.some.inj (by simpa [response,single] using hit)
    exact single_repair (List.find?_some single)
  | none =>
    have twice : (TwoDirections.select g f).map (fun p => p.1 ++ p.2) = some ns := by
      simpa [response,single] using hit
    obtain ⟨p,chosen,rfl⟩ := Option.map_eq_some_iff.mp twice
    exact double_repair (TwoDirections.select_ready chosen)

theorem regional_exact {s : State} {ns moves : Support} (hit : regional s ns = some moves) :
    Repair s.1 s.2 moves := by
  obtain ⟨prior,valid⟩ := Option.filter_eq_some_iff.mp hit
  have sub : moves ⊆ ns := fun v hv => List.contains_iff_mem.mp (List.all_eq_true.mp valid v hv)
  have covers := response_exact prior
  intro a model
  obtain ⟨b,good,local_,fixed⟩ := covers a model
  refine ⟨b,good,(CNF.eval_eq_true_iff ..).mpr ?_,fixed⟩
  intro r hr
  obtain ⟨row,hit⟩ := List.mem_filter.mp hr
  obtain ⟨l,hl,hits⟩ := (touched_iff ..).mp hit
  have near : r ∈ localRows s.2 ns := mem_local.mpr ⟨row,l,hl,sub hits⟩
  exact (CNF.eval_eq_true_iff ..).mp local_ r (List.mem_filter.mpr ⟨near,hit⟩)

theorem bank_exact (s : State) : Repair s.1 s.2 (bank s).flatten := by
  apply repair_family
  intro ns found
  obtain ⟨b,_,hit⟩ := List.mem_filterMap.mp found
  exact regional_exact hit

theorem step_sat (g : Equations) (f : CNF Nat) : Satisfiable (g,step g f) ↔ Satisfiable (g,f) :=
  erase_sat (bank_exact (g,f))

theorem step_sublist (g : Equations) (f : CNF Nat) : (step g f).Sublist f := List.filter_sublist

theorem bank_count (s : State) : (bank s).length ≤ (regions s.2).length :=
  List.length_filterMap_le _ _

theorem close_fixed (s : State) : step s.1 (close s) = close s := by
  have stable (n : Nat) (f : CNF Nat) (budget : f.length ≤ n) :
      step s.1 (((step s.1)^[n]) f) = ((step s.1)^[n]) f := by
    induction n generalizing f with
    | zero =>
      have empty : f = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero budget)
      subst f
      rfl
    | succ n ih =>
      by_cases fixed : step s.1 f = f
      · simpa only [Function.iterate_fixed fixed] using fixed
      · have sub := step_sublist s.1 f
        have less : (step s.1 f).length < f.length :=
          lt_of_le_of_ne sub.length_le (fun h => fixed (sub.eq_of_length h))
        rw [Function.iterate_succ_apply]
        exact ih _ (by omega)
  exact stable s.2.length s.2 le_rfl

theorem close_sat (s : State) : Satisfiable (s.1,close s) ↔ Satisfiable s := by
  have all (n : Nat) : Satisfiable (s.1,((step s.1)^[n]) s.2) ↔ Satisfiable s := by
    induction n with
    | zero => exact Iff.rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_sat,ih]
  exact all _

def solvePrepared (s : State) : Option Bool := JointHull.decidePrepared (s.1,close s)

def direct (s : State) : Option Bool := solvePrepared (expose s)

def attempt (s : State) : Option Bool :=
  (direct s).orElse fun _ => if s.2.all AffineBinaryAbsorption.binary then
    solvePrepared (expose (BlockRepair.afterPairs s)) else none

theorem solve_prepared_exact {s : State} {b : Bool} (hit : solvePrepared s = some b) :
    b = true ↔ Satisfiable s :=
  (JointHull.decide_prepared_exact hit).trans (close_sat s)

theorem direct_exact {s : State} {b : Bool} (hit : direct s = some b) :
    b = true ↔ Satisfiable s :=
  (solve_prepared_exact hit).trans (expose_sat s)

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  cases basic : direct s with
  | some v => exact direct_exact (by simpa [attempt,basic] using hit : direct s = some b)
  | none =>
    by_cases width : s.2.all AffineBinaryAbsorption.binary = true
    · have thin : Thin s.2 := fun r used => decide_eq_true_eq.mp (List.all_eq_true.mp width r used)
      have got : solvePrepared (expose (BlockRepair.afterPairs s)) = some b := by
        simpa [attempt,basic,width] using hit
      exact (solve_prepared_exact got).trans ((expose_sat _).trans (BlockRepair.after_pairs_sat thin))
    · simp [attempt,basic,width] at hit

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair
