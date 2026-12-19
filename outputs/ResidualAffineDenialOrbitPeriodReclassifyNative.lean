import ResidualAffineDenialOrbitPeriodReclassify
import ResidualPhaseAffineProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient.Reclassify

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (Equations encSystem encEqn encNames)
open AffineCoverLeaf (Query)

set_option maxRecDepth 22000
set_option maxHeartbeats 4600000
attribute [local irreducible] ComputableInPolyTime

private abbrev K := encNames
private abbrev G := encSystem
private abbrev E := encEqn
private abbrev D := encList G
private abbrev B := encBool
private abbrev N := encNat
private abbrev Q := encPair G D
private abbrev O := encOption B
private abbrev S := encPair B Q
private abbrev P := encPair K Q

private theorem names_poly : ComputableInPolyTime names Q K :=
  AffineRows.labels_poly.comp ((flatten E).comp (snd G D))

private theorem normalizeSystem_poly :
    ComputableInPolyTime (fun p : List Nat × Equations => p.2.map (AffineRows.canonical p.1))
      (encPair K G) G := by
  let ctx := fst (encPair K G) E
  let row := snd (encPair K G) E
  exact mapWithInput (f := fun (p : List Nat × Equations) e => AffineRows.canonical p.1 e) (snd K G)
    (AffineRows.canonical_poly.comp (ctx.fst'.prod row))

private theorem normalize_poly :
    ComputableInPolyTime (fun p : List Nat × Query => normalize p.1 p.2) P Q := by
  let ctx := fst P G
  let d := snd P G
  let out := mapWithInput (f := fun (p : List Nat × Query) d => d.map (AffineRows.canonical p.1))
    (snd K Q).snd' (normalizeSystem_poly.comp (ctx.fst'.prod d))
  exact (snd K Q).fst'.prod out

attribute [local irreducible] normalize in
private theorem advanceUsing_poly {reduce : Query → Query} (reduce_poly : ComputableInPolyTime reduce Q Q) :
    ComputableInPolyTime (fun p : List Nat × Query => advanceUsing reduce p.1 p.2) P S := by
  let ctx := fst P Q
  let old := ctx.snd'
  let next := snd P Q
  let count := (length_list G).comp (snd G D)
  let smaller := unary_lt' (count.comp next) (count.comp old)
  let canon := normalize_poly.comp (ctx.fst'.prod next)
  let out := smaller.ite ((const (encOut := B) false).prod canon) ((const (encOut := B) true).prod old)
  exact (out.comp ((id' (encIn := P)).prod (reduce_poly.comp (snd K Q)))).of_enc_eq
    (fun _ => by simp only [advanceUsing,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] advanceUsing in
private theorem tickUsing_poly {reduce : Query → Query} (reduce_poly : ComputableInPolyTime reduce Q Q) :
    ComputableInPolyTime (fun p : List Nat × State => tickUsing reduce p.1 p.2) (encPair K S) S :=
  let s := snd K S
  s.fst'.ite s ((advanceUsing_poly reduce_poly).comp ((fst K S).prod s.snd'))

private def payload (q : Query) : Nat := (Q q).length + (K (names q)).length

private def BoundedRows (k : Nat) (q : Query) : Prop :=
  ∀ d ∈ q.2, ∀ e ∈ d, (K e.vars).length ≤ k

private def Bounded (source : Query) (s : State) : Prop :=
  s.2.1 = source.1 ∧ s.2.2.length ≤ (Q source).length ∧
    BoundedWidth (Q source).length s.2 ∧ BoundedRows (payload source) s.2

private theorem source_bound (q : Query) : Bounded q (false,q) := by
  have denials : (D q.2).length ≤ (Q q).length := length_le_encPair_right G D q
  refine ⟨rfl,(length_le_length_encList G _).trans denials,?_,?_⟩
  · intro d hd
    exact (length_le_length_encList E _).trans ((length_le_encList_of_mem G hd).trans denials)
  · intro d hd e he
    have vars : (K e.vars).length ≤ (E e).length := by
      simpa only [encEqn,encAffineEquation_apply] using length_le_encPair_left K B (e.vars,e.rhs)
    have size := vars.trans ((length_le_encList_of_mem E he).trans ((length_le_encList_of_mem G hd).trans denials))
    exact size.trans (Nat.le_add_right ..)

private theorem normalize_payload (ns : List Nat) (q : Query) :
    BoundedRows (K ns).length (normalize ns q) := by
  intro d hd e he
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hd
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
  exact length_encList_sublist N List.filter_sublist

private theorem tickUsing_bound {reduce : Query → Query} (board : ∀ q, (reduce q).1 = q.1)
    (bounded : ∀ k q, BoundedWidth k q → BoundedWidth k (reduce q))
    {source : Query} {s : State} (before : Bounded source s) :
    Bounded source (tickUsing reduce (names source) s) := by
  have frame := (tickUsing_board board (names source) s).trans before.1
  have length := (tickUsing_count reduce (names source) s).trans before.2.1
  have width := tickUsing_width (ns := names source) (bounded _) before.2.2.1
  refine ⟨frame,length,width,?_⟩
  unfold tickUsing
  split
  · exact before.2.2.2
  · unfold advanceUsing
    dsimp only []
    split
    · intro d hd e he
      exact (normalize_payload _ _ d hd e he).trans (Nat.le_add_left ..)
    · exact before.2.2.2

theorem list_bound {A : Type} (enc : A ↪ List Bool) (xs : List A) (cap : Nat)
    (each : ∀ x ∈ xs, (enc x).length ≤ cap) :
    (encList enc xs).length ≤ xs.length*(2*cap+1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := each x List.mem_cons_self
    have tail := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    rw [encList_cons,List.length_append,length_frame,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private def size (q : Query) : Nat :=
  let n := (Q q).length
  let m := payload q
  2*n+4+n*(2*(n*(4*m+5))+1)

private theorem size_bound {source : Query} {s : State} (bounds : Bounded source s) :
    (S s).length ≤ size source := by
  let n := (Q source).length
  let m := payload source
  obtain ⟨base,records,width,rows⟩ := bounds
  have baseBits : (G s.2.1).length ≤ n := by rw [base]; exact length_le_encPair_left G D source
  have denialsBits : (D s.2.2).length ≤ n*(2*(n*(4*m+5))+1) := by
    refine (list_bound G s.2.2 _ (fun d hd => ?_)).trans (Nat.mul_le_mul_right _ records)
    change (encList E d).length ≤ n*(4*m+5)
    refine (list_bound E d (2*m+2) (fun e he => ?_)).trans ?_
    · have h := rows d hd e he
      change (encAffineEquation N e).length ≤ _
      rw [encAffineEquation_apply,length_encPair,encBool_apply,List.length_singleton]
      change 2*(K e.vars).length+1+1 ≤ 2*m+2
      omega
    · have eq : 2*(2*m+2)+1 = 4*m+5 := by omega
      rw [eq]
      exact Nat.mul_le_mul_right _ (width d hd)
  change (encPair B (encPair G D) s).length ≤ _
  rw [length_encPair,encBool_apply,List.length_singleton,length_encPair]
  unfold size
  change 2*1+1+(2*(G s.2.1).length+1+(D s.2.2).length) ≤
    2*n+4+n*(2*(n*(4*m+5))+1)
  omega

private theorem size_polyBounded : PolyBounded (fun q => (Q q).length) size := by
  have n : PolyBounded (fun q => (Q q).length) (fun q => (Q q).length) := .self
  have m : PolyBounded (fun q => (Q q).length) payload := n.add names_poly.polyBounded_length
  have row := ((PolyBounded.const 4).mul m).add (.const 5)
  have pack := ((PolyBounded.const 2).mul (n.mul row)).add (.const 1)
  exact (((PolyBounded.const 2).mul n).add (.const 4)).add (n.mul pack)

attribute [local irreducible] names tickUsing in
theorem sweepUsing_poly {reduce : Query → Query} (p : ComputableInPolyTime reduce Q Q)
    (board : ∀ q, (reduce q).1 = q.1)
    (bounded : ∀ k q, BoundedWidth k q → BoundedWidth k (reduce q)) :
    ComputableInPolyTime (sweepUsing reduce) Q S := by
  let count := unary_add' ((length_list G).comp (snd G D)) (const 1)
  let begin := (const (encOut := B) false).prod (id' (encIn := Q))
  exact (iterateWith_spec names_poly count begin (tickUsing_poly p) (fun q _ s => Bounded q s)
    source_bound (fun _ _ _ _ inv => tickUsing_bound board bounded inv) size_polyBounded
    (fun _ _ _ _ inv => size_bound inv)).1

theorem sweep_poly : ComputableInPolyTime sweep Q S :=
  sweepUsing_poly reduced_poly (fun _ => rfl) (fun _ _ => reduced_width)

attribute [local irreducible] sweepUsing in
theorem closeUsing_poly {reduce : Query → Query} (p : ComputableInPolyTime reduce Q Q)
    (board : ∀ q, (reduce q).1 = q.1)
    (bounded : ∀ k q, BoundedWidth k q → BoundedWidth k (reduce q)) :
    ComputableInPolyTime (closeUsing reduce) Q Q :=
  (snd B Q).comp (sweepUsing_poly p board bounded)

theorem close_poly : ComputableInPolyTime close Q Q :=
  closeUsing_poly reduced_poly (fun _ => rfl) (fun _ _ => reduced_width)

attribute [local irreducible] closeUsing onReduced in
theorem runUsing_poly {reduce : Query → Query} (p : ComputableInPolyTime reduce Q Q)
    (board : ∀ q, (reduce q).1 = q.1)
    (bounded : ∀ k q, BoundedWidth k q → BoundedWidth k (reduce q)) :
    ComputableInPolyTime (runUsing reduce) Q O := by
  let before := fst Q Q
  let after := snd Q Q
  let count := (length_list G).comp (snd G D)
  let took := unary_lt' (count.comp after) (count.comp before)
  let decision := took.ite (onReduced_poly.comp after) (const none)
  exact (decision.comp ((id' (encIn := Q)).prod (closeUsing_poly p board bounded))).of_enc_eq
    (fun q => by simp only [runUsing,Function.comp_apply,decide_eq_true_eq])

theorem run_poly : ComputableInPolyTime run Q O :=
  runUsing_poly reduced_poly (fun _ => rfl) (fun _ _ => reduced_width)

attribute [local irreducible] runUsing PeriodQuotient.finish in
theorem finish_poly : ComputableInPolyTime finish Q O := by
  let out := optionElimWithInput (body := fun (_ : Query) b => some b) run_poly
    PeriodQuotient.finish_poly ((optionSome B).comp (snd Q B))
  exact out.of_enc_eq fun q => by unfold finish; cases run q <;> rfl

#print axioms sweepUsing_poly
#print axioms runUsing_poly
#print axioms sweep_poly
#print axioms close_poly
#print axioms finish_poly
end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.PeriodQuotient.Reclassify
