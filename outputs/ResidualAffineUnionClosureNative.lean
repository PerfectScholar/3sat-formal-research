import ResidualAffineUnionClosure
import ResidualRelativeAffineUnionNative

namespace CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Eqn Equations encEqn encSystem)
open AffineDenialFusion (Query encQuery)
open PrivateXORProjection (Loads encLoads)
open AffineClauseLearning (pin)

private abbrev encLit := BatchBinary.encLit
private abbrev encRow := BatchBinary.encRow

private def rowBudget (n : Nat) : Nat := (n+1)*(16*n+19)

private def TermBudget (n : Nat) (t : Term) : Prop :=
  t.length ≤ n ∧ ∀ l ∈ t, (encNat l.1).length ≤ n

private theorem term_budget {f : Loads} {t : Term} (ht : t ∈ terms f) {n : Nat} (bits : (encLoads f).length ≤ n) :
    TermBudget n t := by
  have bound : (encRow t).length ≤ (encLoads f).length := by
    rcases f with ⟨l,r,s⟩
    simp only [terms,List.mem_cons,List.not_mem_nil,or_false] at ht
    change _ ≤ (encPair encRow (encPair encRow encRow) (l,r,s)).length
    rw [length_encPair,length_encPair]
    change _ ≤ 2*(encRow l).length+1 + (2*(encRow r).length+1+(encRow s).length)
    rcases ht with eq | eq | eq <;> rw [eq] <;> omega
  refine ⟨(length_le_length_encList encLit t).trans (bound.trans bits),fun l hl => ?_⟩
  have a := (length_le_encList_of_mem encLit hl).trans (bound.trans bits)
  change (encPair encNat encBool l).length ≤ n at a
  rw [length_encPair] at a
  omega

private theorem row_bits {e : Eqn} {n : Nat} (width : e.vars.length ≤ 2)
    (names : ∀ v ∈ e.vars, (encNat v).length ≤ n) : (encEqn e).length ≤ 8*n+9 := by
  have vs := (length_encList_le encNat e.vars names).trans (Nat.mul_le_mul_right (2*n+1) width)
  rw [encEqn,encAffineEquation_apply,length_encPair]
  simp only [encBool_apply,List.length_singleton]
  omega

private theorem pins_bits {t : Term} {n : Nat} (ctx : TermBudget n t) :
    (encSystem (Propagation.pins t)).length ≤ rowBudget n := by
  have goalRows (e : Eqn) (he : e ∈ Propagation.pins t) : (encEqn e).length ≤ 8*n+9 := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    apply row_bits (by simp [pin])
    simpa [pin] using ctx.2 l hl
  refine (framed_list_bound encEqn _ _ goalRows).trans ?_
  simpa only [Propagation.pins,List.length_map,rowBudget,show 2*(8*n+9)+1=16*n+19 by omega]
    using Nat.mul_le_mul_right (16*n+19) (ctx.1.trans (Nat.le_succ n))

private theorem emit_bits {F : Equations} {R L : Term} {p : Literal Nat} {n : Nat}
    (ctx : TermBudget n L) (hp : p ∈ L) : (encSystem (emit (((F,R),p),L))).length ≤ rowBudget n := by
  have goalRows (e : Eqn) (he : e ∈ emit (((F,R),p),L)) : (encEqn e).length ≤ 8*n+9 := by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    by_cases forced : forces ((F,R),l) = true
    · rw [ite_eq_left forced]
      apply row_bits (by simp [pin])
      simpa [pin] using ctx.2 l hl
    · rw [ite_eq_right forced]
      apply row_bits (by simp [link])
      intro v hv
      rcases (by simpa [link] using hv : v = l.1 ∨ v = p.1) with rfl | rfl
      · exact ctx.2 l hl
      · exact ctx.2 p hp
  refine (framed_list_bound encEqn _ _ goalRows).trans ?_
  simpa only [emit,List.length_map,rowBudget,show 2*(8*n+9)+1=16*n+19 by omega]
    using Nat.mul_le_mul_right (16*n+19) (ctx.1.trans (Nat.le_succ n))

private theorem pair_bits {F : Equations} {L R : Term} {G : Equations} {n : Nat}
    (left : TermBudget n L) (right : TermBudget n R) (hit : pair (F,(L,R)) = some G) :
    (encSystem G).length ≤ rowBudget n := by
  unfold pair at hit
  dsimp only at hit
  split at hit
  · cases hit
    exact pins_bits right
  · split at hit
    · cases hit
      exact pins_bits left
    · split at hit
      · cases h : L.find? (fun l => !forces ((F,R),l)) with
        | none => simp [h] at hit
        | some l =>
          simp only [h,Option.map_some,Option.some.injEq] at hit
          rw [← hit]
          exact emit_bits left (List.mem_of_find?_eq_some h)
      · cases hit

private theorem convert_bits {F : Equations} {f : Loads} {G : Equations} {n : Nat}
    (bits : (encLoads f).length ≤ n) (hit : convert (F,f) = some G) : (encSystem G).length ≤ rowBudget n := by
  let ts := Binary.live (F,f)
  have bound (t) (ht : t ∈ ts) : TermBudget n t := term_budget (List.mem_filter.mp (List.mem_dedup.mp ht)).1 bits
  change dispatch (F,ts) = some G at hit
  cases h : ts with
  | nil =>
    have shape : [⟨[],true⟩] = G := by simpa [dispatch,h] using hit
    rw [← shape]
    have small : (encSystem [⟨[],true⟩]).length ≤ 1*(16*n+19) := by
      refine (framed_list_bound encEqn [⟨[],true⟩] (8*n+9) ?_).trans ?_
      · intro e he
        obtain rfl : e = ⟨[],true⟩ := by simpa using he
        exact row_bits (by simp) (by simp)
      · simp only [List.length_singleton]; omega
    exact small.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _)))
  | cons l rest =>
    cases rest with
    | nil =>
      have shape : Propagation.pins l = G := by simpa [dispatch,h] using hit
      rw [← shape]
      exact pins_bits (bound l (by simp [h]))
    | cons r rest =>
      cases rest with
      | nil => exact pair_bits (bound l (by simp [h])) (bound r (by simp [h])) (by simpa [dispatch,h] using hit)
      | cons third more => simp [dispatch,h] at hit

private theorem step_poly : ComputableInPolyTime step encState encState := by
  let arg := encPair encState encLoads
  let s := fst encState encLoads
  let f := snd encState encLoads
  have run := convert_poly.comp (s.fst'.fst'.prod f)
  have first := findWithInput (test := fun (s : State) f => (convert (s.1.1,f)).isSome)
    (snd encQuery encFactors) (optionIsSome run)
  let p := fst arg encLoads
  let g := snd arg encLoads
  have unequal : ComputableInPolyTime (fun p : (State × Loads) × Loads => decide (p.2 ≠ p.1.2))
      (encPair arg encLoads) encBool := (bool_not.comp (decide_eq' g p.snd')).of_enc_eq (fun _ => by simp)
  have rest := filterWithInput (test := fun (p : State × Loads) g => decide (g ≠ p.2)) s.snd' unequal
  have more := optionGetDWithInput run (const ([] : Equations))
  have update : ComputableInPolyTime (fun p : State × Loads => insert p.1 p.2) arg encState :=
    ((listAppend' more s.fst'.fst').prod s.fst'.snd').prod rest
  exact optionElimWithInput (body := insert) first id' update

private theorem factors_bits (s : State) : (encFactors s.2).length ≤ (encState s).length := by
  change _ ≤ (encPair encQuery encFactors s).length
  rw [length_encPair]
  exact Nat.le_add_left _ _

private theorem iterate_bounds (s : State) (i : Nat) :
    let t := step^[i] s
    t.2.Sublist s.2 ∧ t.1.2 = s.1.2 ∧
      (encSystem t.1.1).length ≤ (encSystem s.1.1).length + i * rowBudget (encState s).length := by
  induction i with
  | zero => exact ⟨List.Sublist.refl _,rfl,by simp⟩
  | succ i ih =>
    let t := step^[i] s
    obtain ⟨kept,plain,bound⟩ : t.2.Sublist s.2 ∧ t.1.2 = s.1.2 ∧
        (encSystem t.1.1).length ≤ (encSystem s.1.1).length + i * rowBudget (encState s).length := ih
    rw [Function.iterate_succ_apply']
    change (step t).2.Sublist s.2 ∧ (step t).1.2 = s.1.2 ∧ _
    refine ⟨(step_sublist t).trans kept,?_,?_⟩
    · cases h : pick t <;> simpa [step,h,insert] using plain
    · cases h : pick t with
      | none =>
        change (encSystem (step t).1.1).length ≤ _
        rw [show step t = t by simp [step,h],Nat.succ_mul]
        omega
      | some f =>
        obtain ⟨G,reduced⟩ := pick_convert h
        have item : (encLoads f).length ≤ (encFactors s.2).length :=
          length_le_encList_of_mem encLoads (kept.subset (pick_mem h))
        have size := item.trans (factors_bits s)
        have fresh := convert_bits size reduced
        have rows : (step t).1.1 = G ++ t.1.1 := by simp [step,h,insert,reduced]
        change (encSystem (step t).1.1).length ≤ _
        rw [rows]
        have add : (encSystem (G ++ t.1.1)).length = (encSystem G).length + (encSystem t.1.1).length := by
          change (encList encEqn _).length = (encList encEqn _).length + (encList encEqn _).length
          simp only [length_encList,List.map_append,List.sum_append]
        rw [add,Nat.succ_mul]
        omega

set_option maxHeartbeats 2000000 in
private theorem iterated_encoding_bound (s : State) (i : Nat) (within : i ≤ s.2.length) :
    (encState (step^[i] s)).length ≤ (encState s).length + 4*(encState s).length*rowBudget (encState s).length := by
  let t := step^[i] s
  let extra := (encState s).length * rowBudget (encState s).length
  obtain ⟨kept,plain,board⟩ : t.2.Sublist s.2 ∧ t.1.2 = s.1.2 ∧ _ := iterate_bounds s i
  have fbits : (encFactors t.2).length ≤ (encFactors s.2).length := length_encList_sublist encLoads kept
  have count := within.trans ((length_le_length_encList encLoads s.2).trans (factors_bits s))
  have cap : (encSystem t.1.1).length ≤ (encSystem s.1.1).length + extra :=
    board.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  rw [Nat.mul_assoc]
  change (encState t).length ≤ (encState s).length + 4*extra
  simp only [encState,encQuery,length_encPair,plain]
  omega

set_option maxHeartbeats 2000000 in
theorem close_poly : ComputableInPolyTime close encState encState := by
  let fs := snd encQuery encFactors
  let count := (length_list encLoads).comp fs
  have size : PolyBounded (fun s : State => (encState s).length) (fun s => (encState s).length) := PolyBounded.self
  have rows := (size.add (.const 1)).mul (((PolyBounded.const 16).mul size).add (.const 19))
  have budget := size.add (((PolyBounded.const 4).mul size).mul rows)
  exact iterateWith (par := id) (step := fun (_ : State) => step) id' count id'
    (step_poly.comp (snd encState encState)) budget iterated_encoding_bound

private theorem decideClosed_poly : ComputableInPolyTime decideClosed encState (encOption encBool) := by
  have isEmpty : ComputableInPolyTime (List.isEmpty : List Loads → Bool) encFactors encBool := by fun_prop
  exact (isEmpty.comp (snd encQuery encFactors)).ite decideJoined_poly Binary.solve_poly

theorem solve_poly : ComputableInPolyTime solve encState (encOption encBool) :=
  decideClosed_poly.comp (close_poly.comp Propagation.strengthen_poly)

def solveQuery (q : Query) : Option Bool := solve (SharedXORFactors.normalize q)

theorem solveQuery_exact {q : Query} {b : Bool} (hit : solveQuery q = some b) : b = true ↔ AffineClauseVolume.Satisfiable q :=
  (solve_exact hit).trans (normalize_sat q)

theorem solveQuery_poly : ComputableInPolyTime solveQuery encQuery (encOption encBool) :=
  solve_poly.comp SharedXORFactors.normalize_poly

end CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure

#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.close_poly
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.solveQuery_exact
#print axioms CanonicalResidual.PhaseJoin.SharedXORFactors.AffineUnion.Closure.solveQuery_poly
