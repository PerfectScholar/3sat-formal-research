import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathSymbolic
import ResidualAffinePhaseMaskRankOneClosureNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 1400000
set_option maxRecDepth 4450

abbrev Key := Nat × Nat
abbrev Query := Equations × Bank
abbrev Mixed := Equations × CNF Nat

def token (x : Option Nat) : Nat := x.elim 0 (·+1)

def key (p : Cell) : Key :=
  let l := token p.1.1
  let r := token p.2.1
  (min l r,max l r)

def wire (v : Nat) : Nat := 2*v

def name (k : Key) : Nat := 2*Nat.pair k.1 k.2+1

def observed (k : Key) : Eqn := ⟨[name k,wire k.1,wire k.2],false⟩

def zeroWire : Eqn := ⟨[wire 0],false⟩

def liftEquation (e : Eqn) : Eqn := ⟨e.vars.map (fun v => wire (v+1)),e.rhs⟩

def keys (bank : Bank) : List Key := (bank.flatten.map key).dedup

def emitted (p : Cell) : Literal Nat := (name (key p),!(equality p).rhs)

def clause (t : Track) : Clause Nat := (t.map emitted).dedup

def compile (q : Query) : Mixed :=
  (zeroWire :: q.1.map liftEquation ++ (keys q.2).map observed,q.2.map clause)

def Holds (q : Query) (a : Assignment) : Prop :=
  q.1.Holds a ∧ ∀ t ∈ q.2,keeps a t = true

def Satisfiable (q : Query) : Prop := ∃ a : Assignment,Holds q a

def project (b : Assignment) : Assignment := fun v => b (wire (v+1))

def wireValue (a : Assignment) (v : Nat) : Bool := if v = 0 then false else a (v-1)

def lift (a : Assignment) (v : Nat) : Bool :=
  if v % 2 = 0 then wireValue a (v/2) else
    let k := Nat.unpair (v/2)
    wireValue a k.1 + wireValue a k.2

theorem name_injective : Function.Injective name := by
  intro k m same
  have pair : Nat.pair k.1 k.2 = Nat.pair m.1 m.2 := by unfold name at same; omega
  simpa only [Nat.unpair_pair,Prod.eta] using congrArg Nat.unpair pair

theorem key_exchange (p : Cell) : key (p.2,p.1) = key p := by
  simp [key,min_comm,max_comm]

theorem key_signs (p : Cell) (left right : Bool) :
    key ((p.1.1,left),(p.2.1,right)) = key p := rfl

theorem keys_exact (bank : Bank) (k : Key) :
    k ∈ keys bank ↔ ∃ t ∈ bank,∃ p ∈ t,key p = k := by
  simp only [keys,List.mem_dedup,List.mem_map,List.mem_flatten]
  constructor
  · rintro ⟨p,⟨t,ht,hp⟩,rfl⟩
    exact ⟨t,ht,p,hp,rfl⟩
  · rintro ⟨t,ht,p,hp,rfl⟩
    exact ⟨p,⟨t,ht,hp⟩,rfl⟩

theorem one_definition_per_key (bank : Bank) : ((keys bank).map observed).Nodup := by
  apply (List.nodup_dedup _).map
  intro a b h
  have names := congrArg (fun e : Eqn => e.vars.head?) h
  exact name_injective (Option.some.inj names)

private theorem lift_wire (a : Assignment) (v : Nat) : lift a (wire v) = wireValue a v := by
  have m : wire v % 2 = 0 := by unfold wire; omega
  have d : wire v / 2 = v := by unfold wire; omega
  simp [lift,m,d]

private theorem lift_name (a : Assignment) (k : Key) :
    lift a (name k) = wireValue a k.1 + wireValue a k.2 := by
  have m : name k % 2 ≠ 0 := by unfold name; omega
  have d : name k / 2 = Nat.pair k.1 k.2 := by unfold name; omega
  simp [lift,m,d,Nat.unpair_pair]

theorem project_lift (a : Assignment) : project (lift a) = a := by
  funext v
  simp [project,lift_wire,wireValue]

private theorem lifted_equation (b : Assignment) (e : Eqn) :
    (liftEquation e).Holds b ↔ e.Holds (project b) := by
  simp only [liftEquation,AffineEquation.Holds,List.map_map,Function.comp_def]
  rfl

private theorem zero_exact (b : Assignment) : zeroWire.Holds b ↔ b (wire 0) = false := by
  simp [AffineEquation.Holds,zeroWire]

private theorem observation_exact (b : Assignment) (k : Key) :
    (observed k).Holds b ↔ b (name k) = b (wire k.1) + b (wire k.2) := by
  simp only [observed,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  cases b (name k) <;> cases b (wire k.1) <;> cases b (wire k.2) <;> decide

private theorem key_sum {b : Assignment} (zero : b (wire 0) = false) (p : Cell) :
    b (wire (key p).1) + b (wire (key p).2) = ((equality p).vars.map (project b)).sum := by
  have slot (s : Option Nat) : b (wire (token s)) = (s.toList.map (project b)).sum := by
    cases s
    · exact zero
    · simp [project,token]
  simp only [equality,List.map_append,List.sum_append,← slot,key]
  by_cases h : token p.1.1 ≤ token p.2.1
  · simp only [min_eq_left h,max_eq_right h]
  · have rev : token p.2.1 ≤ token p.1.1 := by omega
    simp only [min_eq_right rev,max_eq_left rev,add_comm]

theorem literal_exact {b : Assignment} (zero : b (wire 0) = false) {p : Cell}
    (defined : (observed (key p)).Holds b) :
    (emitted p).eval b = true ↔ read (project b) p.1 ≠ read (project b) p.2 := by
  change (emitted p).eval b = true ↔ ¬ (read (project b) p.1 = read (project b) p.2)
  rw [not_congr (equality_exact (project b) p).symm]
  have u := (observation_exact b (key p)).mp defined
  rw [key_sum zero p] at u
  simp only [emitted,Literal.eval,beq_iff_eq,AffineEquation.Holds,← u]
  cases b (name (key p)) <;> cases (equality p).rhs <;> decide

private theorem clause_exact {b : Assignment} (zero : b (wire 0) = false) (t : Track)
    (defs : ∀ p ∈ t,(observed (key p)).Holds b) : (clause t).eval b = true ↔ keeps (project b) t = true := by
  rw [keeps_iff_mismatch,mismatches]
  rw [Clause.eval_eq_true_iff,List.any_eq_true]
  constructor
  · rintro ⟨l,seen,yes⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp seen)
    exact ⟨p,hp,bne_iff_ne.mpr ((literal_exact zero (defs p hp)).mp (beq_iff_eq.mpr yes))⟩
  · rintro ⟨p,hp,yes⟩
    exact ⟨emitted p,List.mem_dedup.mpr (List.mem_map_of_mem hp),
      beq_iff_eq.mp ((literal_exact zero (defs p hp)).mpr (bne_iff_ne.mp yes))⟩

theorem compile_projects {q : Query} {b : Assignment} (sat : AffineUnitPropagation.Holds (compile q) b) :
    Holds q (project b) := by
  have base := ((AffineRelativeBasis.holds_append _ _ _).mp
    (fun e he => sat.1 e (List.mem_cons_of_mem _ he))).1
  have zero := (zero_exact b).mp (sat.1 zeroWire List.mem_cons_self)
  refine ⟨fun e he => (lifted_equation b e).mp (base _ (List.mem_map_of_mem he)),?_⟩
  intro t ht
  have defs (p : Cell) (hp : p ∈ t) : (observed (key p)).Holds b :=
    sat.1 _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem
      ((keys_exact _ _).mpr ⟨t,ht,p,hp,rfl⟩))))
  exact (clause_exact zero t defs).mp ((CNF.eval_eq_true_iff ..).mp sat.2 _ (List.mem_map_of_mem ht))

theorem compile_lifts {q : Query} {a : Assignment} (sat : Holds q a) :
    AffineUnitPropagation.Holds (compile q) (lift a) := by
  have zero : lift a (wire 0) = false := (lift_wire a 0).trans rfl
  have defs (k : Key) : (observed k).Holds (lift a) := by
    rw [observation_exact,lift_name,lift_wire,lift_wire]
  constructor
  · intro e he
    rcases List.mem_cons.mp he with rfl | inside
    · exact (zero_exact _).mpr zero
    rcases List.mem_append.mp inside with h | h
    · obtain ⟨source,hs,rfl⟩ := List.mem_map.mp h
      rw [lifted_equation,project_lift]
      exact sat.1 source hs
    · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
      exact defs k
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hc
    exact (clause_exact zero t (fun p _ => defs (key p))).mpr (by rw [project_lift]; exact sat.2 t ht)

theorem compile_exact (q : Query) (a : Assignment) : Holds q a ↔
    ∃ b : Assignment,project b = a ∧ AffineUnitPropagation.Holds (compile q) b := by
  constructor
  · intro sat
    exact ⟨lift a,project_lift a,compile_lifts sat⟩
  · rintro ⟨b,rfl,sat⟩
    exact compile_projects sat

theorem compile_sat (q : Query) : AffineClauseVolume.Satisfiable (compile q) ↔ Satisfiable q :=
  ⟨fun ⟨b,sat⟩ => ⟨project b,compile_projects sat⟩,fun ⟨a,sat⟩ => ⟨lift a,compile_lifts sat⟩⟩

def attempt (q : Query) : Option Bool :=
  let closed := RankOneClosure.close (compile q)
  if closed.2.isEmpty then some (XORSAT.solve closed.1) else PlaneWords.solve closed

theorem attempt_exact {q : Query} {b : Bool} (hit : attempt q = some b) : b = true ↔ Satisfiable q := by
  let closed := RankOneClosure.close (compile q)
  have reduced : AffineClauseVolume.Satisfiable closed ↔ Satisfiable q :=
    (exists_congr (RankOneClosure.close_exact (compile q))).trans (compile_sat q)
  cases nil : closed.2.isEmpty
  · exact (PlaneWords.solve_exact (by simpa [attempt,closed,show (RankOneClosure.close (compile q)).2.isEmpty = false from nil]
      using hit)).trans reduced
  · have nil' := List.isEmpty_iff.mp nil
    have result : XORSAT.solve closed.1 = b := by
      simpa [attempt,closed,show (RankOneClosure.close (compile q)).2.isEmpty = true from nil] using hit
    rw [← result,XORSAT.solve_eq_true_iff,← reduced]
    exact exists_congr (fun a => by simp [nil',CNF.eval_nil])

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic
