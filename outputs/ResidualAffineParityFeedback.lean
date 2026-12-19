import ResidualAffineParityBoardProjection

/-! Feed an exact regional summary back into the affine board before looking for the next region. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State)
open PhaseJoin
open AffineRows (Eqn Equations)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (localRows outsideRows mem_local mem_outside)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions translated)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (regions region_agree)

abbrev Move := Support × Equations

def offer (s : State) (ns : Support) : Option Move :=
  if (localRows s.2 ns).isEmpty then none else (BoardProjection.packet s ns).map (ns,·)

def select (s : State) : Option Move := (regions s.2).findSome? (offer s)

def applyMove (s : State) (move : Move) : State :=
  (s.1 ++ move.2,outsideRows s.2 move.1)

def step (s : State) : State := (select s).elim s (applyMove s)

def tick (p : State × Bool) : State × Bool :=
  if p.2 then p else (select p.1).elim (p.1,true) (fun move => (applyMove p.1 move,false))

def close (s : State) : State := (tick^[s.2.length] (s,false)).1

def answer (s : State) : Option Bool :=
  if s.2.contains [] || !XORSAT.solve s.1 then some false
  else if s.2.isEmpty then some true else none

def attempt (s : State) : Option Bool := answer (close (BatchRepair.expose s))

private theorem offer_exact {s : State} {ns : Support} {move : Move} (hit : offer s ns = some move) :
    ∃ reply, move = (ns,reply) ∧ (localRows s.2 ns).isEmpty = false ∧
      BoardProjection.packet s ns = some reply := by
  by_cases empty : (localRows s.2 ns).isEmpty = true
  · simp only [offer,empty,ite_true,reduceCtorEq] at hit
  · have active := Bool.eq_false_iff.mpr empty
    have found : (BoardProjection.packet s ns).map (ns,·) = some move := by
      simpa only [offer,ite_eq_right empty] using hit
    obtain ⟨reply,check,rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨reply,rfl,active,check⟩

theorem select_exact {s : State} {ns : Support} {reply : Equations} (hit : select s = some (ns,reply)) :
    ns ∈ regions s.2 ∧ (localRows s.2 ns).isEmpty = false ∧
      BoardProjection.packet s ns = some reply := by
  obtain ⟨region,seen,offered⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨summary,identified,active,fit⟩ := offer_exact offered
  cases identified
  exact ⟨seen,active,fit⟩

theorem apply_move_exact {s : State} {ns : Support} {reply : Equations} (active : ns ∈ regions s.2)
    (hit : BoardProjection.packet s ns = some reply) :
    Satisfiable (applyMove s (ns,reply)) ↔ Satisfiable s := by
  have law := BoardProjection.packet_law s ns active reply hit
  constructor
  · rintro ⟨a,combined,exterior⟩
    obtain ⟨base,ok⟩ := (AffineRelativeBasis.holds_append _ _ a).mp combined
    obtain ⟨b,valid,inside,fixed⟩ := law.repair base ok
    refine ⟨b,valid,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r used
    cases touched : TwoTerminal.touches ns r
    · have away : r ∈ outsideRows s.2 ns := List.mem_filter.mpr ⟨used,by simp [touched]⟩
      have equal := Clause.eval_congr (fun l hl => fixed l.1 ((mem_outside.mp away).2 l hl))
      exact equal.trans ((CNF.eval_eq_true_iff ..).mp exterior r away)
    · exact (CNF.eval_eq_true_iff ..).mp inside r (List.mem_filter.mpr ⟨used,touched⟩)
  · rintro ⟨a,base,cnf⟩
    have inside : (localRows s.2 ns).eval a = true := (CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp cnf r (mem_local.mp hr).1)
    exact ⟨a,(AffineRelativeBasis.holds_append _ _ a).mpr ⟨base,law.accepts base inside⟩,
      (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp cnf r (mem_outside.mp hr).1)⟩

theorem step_exact (s : State) : Satisfiable (step s) ↔ Satisfiable s := by
  cases found : select s with
  | none => simp [step,found]
  | some m =>
    obtain ⟨ns,reply⟩ := m
    obtain ⟨active,_,hit⟩ := select_exact found
    simpa only [step,found,Option.elim_some] using apply_move_exact active hit

theorem step_sublist (s : State) : (step s).2.Sublist s.2 := by
  cases found : select s with
  | none => simpa only [step,found,Option.elim_none] using List.Sublist.refl s.2
  | some m =>
    simpa only [step,found,Option.elim_some,applyMove,outsideRows] using
      (List.filter_sublist (p := fun r => !TwoTerminal.touches m.1 r) (l := s.2))

theorem selected_length_lt {s : State} {ns : Support} {reply : Equations}
    (hit : select s = some (ns,reply)) : (step s).2.length < s.2.length := by
  obtain ⟨_,active,_⟩ := select_exact hit
  have nonempty : localRows s.2 ns ≠ [] := by
    intro h
    simp [h] at active
  obtain ⟨r,seen⟩ := List.exists_mem_of_ne_nil _ nonempty
  obtain ⟨used,l,hl,inside⟩ := mem_local.mp seen
  have missing : r ∉ outsideRows s.2 ns := fun hr => (mem_outside.mp hr).2 l hl inside
  have sub := step_sublist s
  have clear : (step s).2 ≠ s.2 := by
    intro same
    apply missing
    simpa only [step,hit,Option.elim_some,applyMove] using (same.symm ▸ used : r ∈ (step s).2)
  exact Nat.lt_of_le_of_ne sub.length_le (fun same => clear (sub.eq_of_length same))

theorem step_fixed_iff (s : State) : step s = s ↔ select s = none := by
  constructor
  · intro same
    cases found : select s with
    | none => rfl
    | some m =>
      obtain ⟨ns,reply⟩ := m
      exact (Nat.lt_irrefl _ (same ▸ selected_length_lt found)).elim
  · intro none
    simp [step,none]

theorem tick_refines (p : State × Bool) (safe : p.2 = true → step p.1 = p.1) :
    (tick p).1 = step p.1 ∧ ((tick p).2 = true → step (tick p).1 = (tick p).1) := by
  obtain ⟨s,locked⟩ := p
  cases locked
  · cases found : select s with
    | none => simp [tick,step,found]
    | some move => simp [tick,step,found]
  · have fixed := safe rfl
    exact ⟨fixed.symm,fun _ => fixed⟩

theorem close_eq_iterate (s : State) : close s = step^[s.2.length] s := by
  have trace (n : Nat) : ((tick^[n]) (s,false)).1 = step^[n] s ∧
      (((tick^[n]) (s,false)).2 = true → step ((tick^[n]) (s,false)).1 = ((tick^[n]) (s,false)).1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      obtain ⟨first,safe⟩ := tick_refines _ ih.2
      exact ⟨first.trans (congrArg step ih.1),safe⟩
  exact (trace s.2.length).1

theorem iterate_fixed (fuel : Nat) (s : State) (enough : s.2.length ≤ fuel) :
    step^[fuel] s = step (step^[fuel] s) := by
  induction fuel generalizing s with
  | zero =>
    cases found : select s with
    | none => exact ((step_fixed_iff s).mpr found).symm
    | some m =>
      obtain ⟨ns,reply⟩ := m
      have lower := selected_length_lt found
      omega
  | succ n ih =>
    cases found : select s with
    | none =>
      have fixed := (step_fixed_iff s).mpr found
      simpa only [Function.iterate_fixed fixed] using fixed.symm
    | some m =>
      obtain ⟨ns,reply⟩ := m
      have lower := selected_length_lt found
      rw [Function.iterate_succ_apply]
      exact ih (step s) (by omega)

theorem close_stalled (s : State) : select (close s) = none := by
  rw [close_eq_iterate]
  exact (step_fixed_iff _).mp (iterate_fixed s.2.length s le_rfl).symm

theorem iterate_exact (fuel : Nat) (s : State) : Satisfiable (step^[fuel] s) ↔ Satisfiable s := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',step_exact,ih]

theorem close_exact (s : State) : Satisfiable (close s) ↔ Satisfiable s :=
  (close_eq_iterate s) ▸ iterate_exact _ s

theorem answer_exact {s : State} {b : Bool} (hit : answer s = some b) :
    b = true ↔ Satisfiable s := by
  unfold answer at hit
  split at hit
  · rename_i dead
    obtain rfl := Option.some.inj hit
    refine iff_of_false (by decide) ?_
    rintro ⟨a,base,model⟩
    have contra : s.2.contains [] = true ∨ XORSAT.solve s.1 = false := by simpa using dead
    rcases contra with empty | inconsistent
    · have bad := (CNF.eval_eq_true_iff ..).mp model [] (List.contains_iff_mem.mp empty)
      simp at bad
    · have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,base⟩
      rw [yes] at inconsistent
      contradiction
  · rename_i live
    split at hit
    · rename_i empty
      obtain rfl := Option.some.inj hit
      have sat : XORSAT.solve s.1 = true := by
        cases h : XORSAT.solve s.1 <;> simp_all
      obtain ⟨a,base⟩ := (XORSAT.solve_eq_true_iff _).mp sat
      have cleared : s.2 = [] := List.isEmpty_iff.mp empty
      exact ⟨fun _ => ⟨a,base,by simp [cleared]⟩,fun _ => rfl⟩
    · contradiction

theorem attempt_exact {s : State} {b : Bool} (hit : attempt s = some b) :
    b = true ↔ Satisfiable s :=
  (answer_exact hit).trans ((close_exact _).trans (BatchRepair.expose_sat s))

def SupportsFrom (original current : Equations) : Prop :=
  ∀ e ∈ current, e.vars = [] ∨ ∃ r ∈ original, e.vars.Sublist r.vars

theorem supports_refl (g : Equations) : SupportsFrom g g :=
  fun e used => .inr ⟨e,used,List.Sublist.refl _⟩

theorem supports_trans {f g h : Equations} (fg : SupportsFrom f g) (gh : SupportsFrom g h) :
    SupportsFrom f h := by
  intro e used
  rcases gh e used with empty | ⟨r,hr,sub⟩
  · exact .inl empty
  · rcases fg r hr with empty | ⟨p,hp,more⟩
    · exact .inl (List.sublist_nil.mp (empty ▸ sub))
    · exact .inr ⟨p,hp,sub.trans more⟩

theorem packet_shape {s : State} {ns : Support} {reply : Equations}
    (hit : BoardProjection.packet s ns = some reply) :
    reply.length ≤ 1 ∧ SupportsFrom s.1 reply := by
  change checks (BoardProjection.projected s.1 ns,localRows s.2 ns) (BoardProjection.interface s.1 ns) =
    some reply at hit
  cases picked : BoardProjection.interface s.1 ns with
  | nil =>
    rw [picked] at hit
    obtain ⟨flag,_,rfl⟩ := Option.map_eq_some_iff.mp hit
    cases flag <;> simp [SupportsFrom,impossible]
  | cons e tail =>
    cases tail with
    | nil =>
      rw [picked] at hit
      obtain ⟨l,_,more⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨r,_,rfl⟩ := Option.map_eq_some_iff.mp more
      have used : e ∈ BoardProjection.interface s.1 ns := by rw [picked]; exact List.mem_cons_self
      have listed : e ∈ (s.1.map (fragment ns)).reverse :=
        (AffineRelativeBasis.select_sublist (directions (BoardProjection.projected s.1 ns))
          (s.1.map (fragment ns))).subset used
      obtain ⟨p,hp,h⟩ := List.mem_map.mp (List.mem_reverse.mp listed)
      have small : ∃ row ∈ s.1, e.vars.Sublist row.vars := by
        refine ⟨p,hp,?_⟩
        rw [← h]
        exact List.filter_sublist
      cases l <;> cases r <;> simp [admit,impossible,atBit,SupportsFrom,small]
    | cons d rest => simp [picked,checks] at hit

theorem step_supports (s : State) : SupportsFrom s.1 (step s).1 := by
  cases found : select s with
  | none => simpa only [step,found,Option.elim_none] using supports_refl s.1
  | some m =>
    obtain ⟨ns,reply⟩ := m
    have shape := (packet_shape (select_exact found).2.2).2
    intro e used
    have fromEither : e ∈ s.1 ++ reply := by simpa only [step,found,Option.elim_some,applyMove] using used
    exact (List.mem_append.mp fromEither).elim (supports_refl s.1 e) (shape e)

private theorem projected_directions_mono {old new : Equations} {ns : Support} {a t : Nat → Bool}
    (base : new.Holds a) (stronger : ∀ b, new.Holds b → old.Holds b)
    (hom : (directions (BoardProjection.projected new ns)).Holds t) :
    (directions (BoardProjection.projected old ns)).Holds t := by
  let b (v : Nat) := t v + a v
  have cancel : (fun v => b v + a v) = t := by
    funext v
    change (t v + a v) + a v = t v
    cases t v <;> cases a v <;> decide
  have projectedNew : (BoardProjection.projected new ns).Holds b :=
    (translated _ a b (BoardProjection.projected_preserves base ns)).mpr (cancel.symm ▸ hom)
  obtain ⟨w,hw,fixed⟩ := (BoardProjection.projected_exact new ns b).mp projectedNew
  have projectedOld : (BoardProjection.projected old ns).Holds b :=
    (BoardProjection.projected_exact old ns b).mpr ⟨w,stronger w hw,fixed⟩
  have homOld := (translated _ a b (BoardProjection.projected_preserves (stronger a base) ns)).mp projectedOld
  rwa [cancel] at homOld

theorem rank_le_disjoint_append {g reply : Equations} {ns : Support} {a : Nat → Bool}
    (base : (g ++ reply).Holds a) (away : ∀ e ∈ reply, ∀ v ∈ e.vars, v ∉ ns) :
    (BoardProjection.interface (g ++ reply) ns).length ≤ (BoardProjection.interface g ns).length := by
  refine (BoardProjection.interface_cap_iff _ _ _).mpr ⟨BoardProjection.interface g ns,le_rfl,?_⟩
  intro t hom
  have lower : (directions (BoardProjection.projected g ns)).Holds t :=
    projected_directions_mono base (fun b full => ((AffineRelativeBasis.holds_append _ _ b).mp full).1) hom
  have kept := AffineRelativeBasis.select_exact (directions (BoardProjection.projected g ns))
    (g.map (fragment ns)) t lower
  have neutral : AffineSystem.Holds (reply.map (fragment ns)) t := by
    intro e used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    have gone : r.vars.filter ns.contains = [] := List.filter_eq_nil_iff.mpr
      (fun v hv inside => away r hr v hv (List.contains_iff_mem.mp inside))
    simp [fragment,gone,AffineEquation.Holds,← Bool.zero_eq_false]
  rw [List.map_append,AffineRelativeBasis.holds_append]
  exact kept.trans (and_iff_left neutral).symm

theorem selected_rank_le {s : State} {ns ms : Support} {reply : Equations} {a : Nat → Bool}
    (chosen : select s = some (ns,reply)) (remaining : ms ∈ regions s.2) (different : ns ≠ ms)
    (base : (step s).1.Holds a) :
    (BoardProjection.interface (step s).1 ms).length ≤ (BoardProjection.interface s.1 ms).length := by
  obtain ⟨active,_,hit⟩ := select_exact chosen
  have law := BoardProjection.packet_law s ns active reply hit
  have away : ∀ e ∈ reply, ∀ v ∈ e.vars, v ∉ ms :=
    fun e he v hv conflict => different (region_agree active remaining (law.within e he hv) conflict)
  rw [step,chosen,Option.elim_some] at base ⊢
  exact rank_le_disjoint_append base away


end CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback
