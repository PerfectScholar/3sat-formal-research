import ResidualScopeQuadraticConditioningBarrier
import ResidualScopeQuadraticPinCheck
import ResidualScopeQuadraticMomentsBarrier

/-! All offered rows of the sparse pure inputs survive the actual pin check. -/
namespace CanonicalResidual.NAE.QuadraticMoments.PinCheck

open Cslib.Logic.PL Cslib.Complexity
open SameScopeTrim (Table value)

private def inflate (m : Nat → Bool) (i : Nat) : Bool :=
  if i % 2 = 0 then m (atom (i / 4))
  else
    let p := Nat.unpair (i / 2)
    m (pair (p.1 / 2) (p.2 / 2))

private theorem inflate_atom (m : Nat → Bool) (x : Nat) :
    inflate m (atom x) = m (atom (x/2)) := by
  simp [inflate,atom,show 2*x/4 = x/2 by omega]

private theorem inflate_pair (m : Nat → Bool) (x y : Nat) :
    inflate m (pair x y) = m (pair (x/2) (y/2)) := by
  by_cases same : x = y
  · subst y
    simp [pair,inflate_atom]
  · have code (n : Nat) : (2*n+1) % 2 ≠ 0 ∧ (2*n+1)/2 = n := by omega
    simp only [pair, same, ite_false, inflate, (code _).1, (code _).2, Nat.unpair_pair]
    rcases le_total x y with before | after
    · simp [min_eq_left before,max_eq_right before]
    · rw [min_eq_right after,max_eq_left after]
      change m (pair (y/2) (x/2)) = m (pair (x/2) (y/2))
      rw [pair_comm (y/2) (x/2)]

private theorem kept_inflate {s : Finset Nat} {a m : Nat → Bool} (pins : Anchored s a m) :
    Anchored (s.image (2* ·)) (fun x => a (x/2)) (inflate m) := by
  constructor
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    change inflate m (atom (2*v)) = a (2*v/2)
    rw [inflate_atom,show 2*v/2 = v by omega]
    exact pins.1 v hv
  · intro x hx y
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hx
    change inflate m (pair (2*v) y) = (a (2*v/2) && inflate m (atom y))
    rw [inflate_atom,inflate_pair,show 2*v/2 = v by omega]
    exact pins.2 v hv _

private theorem lift_triangle (m : Nat → Bool) (x y z : SharedSelectors.Lit) :
    (triangle (SharedSelectors.lift x) (SharedSelectors.lift y) (SharedSelectors.lift z)).Holds
      (inflate m) ↔ (triangle x y z).Holds m := by
  have doubled (n : Nat) : 2*n/2 = n := by omega
  have added (u v w : SharedSelectors.Lit) :
      (addAtom (SharedSelectors.lift u) (SharedSelectors.lift v) (SharedSelectors.lift w)).map (inflate m) =
        (addAtom u v w).map m := by
    by_cases signs : v.2 = w.2 <;>
      simp [addAtom,SharedSelectors.lift,signs,inflate_atom,doubled]
  simp only [triangle,AffineEquation.Holds,List.map_append,List.map_cons,List.map_nil]
  rw [added x y z,added y x z,added z x y]
  simp only [inflate_pair,SharedSelectors.lift,doubled]

private theorem compiled_model {es : Hypergraph} (uniform : ThreeUniform es) {m : Nat → Bool}
    (model : (equations (encode es)).Holds m) :
    (prepare (SharedSelectors.compile (encode es))).1.Holds (inflate m) := by
  change (equations (SharedSelectors.compile (encode es))).Holds (inflate m)
  rw [pure_compile uniform]
  intro e he
  obtain ⟨rr,hrr,rfl⟩ := List.mem_map.mp he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hrr
  have src := model (row r) (List.mem_map_of_mem hr)
  obtain ⟨x,y,z,rfl⟩ := List.length_eq_three.mp (uniform_encode es uniform r hr).1
  exact (lift_triangle m x y z).mpr src

theorem expanded_every_row_admitted {es : Hypergraph} (uniform : ThreeUniform es)
    (expands : LargeUnions es 4) {t : Table}
    (ht : t ∈ ScopePairLift.lift (ScopeConsistency.tables (encode es))) {w : List Bool} (hw : w ∈ t.2) :
    accepts (prepare (SharedSelectors.compile (encode es))) (tagPins t.1 w) = true := by
  obtain ⟨base,sub,small,names,read⟩ := ScopeAffineFeedback.lifted_description uniform ht
  let a := value t.1 w
  have local_ := (read a).mp ⟨w,hw,fun _ _ => rfl⟩
  obtain ⟨m,model,anchors⟩ := expanded_anchor_extends uniform expands sub small local_
  refine accepts_anchored (compiled_model uniform model) (kept_inflate anchors) ?_
  intro v hv
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hv
  have shape : t.1.toFinset = base.biUnion id := names
  have inside : n ∈ base.biUnion id := by rw [← shape]; exact List.mem_toFinset.mpr hn
  exact ⟨Finset.mem_image_of_mem _ inside,by simp [a]⟩

theorem expanded_attempt_declines {es : Hypergraph} (uniform : ThreeUniform es)
    (expands : LargeUnions es 4) : attempt (encode es) = none := by
  let ts := ScopePairLift.lift (ScopeConsistency.tables (encode es))
  let plan := prepare (SharedSelectors.compile (encode es))
  obtain ⟨_,live⟩ := ScopeAffineFeedback.expanded_nae_fixed uniform expands
  have all : dead plan ts = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨t,ht,check⟩ := List.any_eq_true.mp bad
    have nonempty : t.2 ≠ [] := by
      intro empty
      have closed : ScopeConsistency.emptyTable ts = true := List.any_eq_true.mpr ⟨t,ht,by simp [empty]⟩
      simp [ts,live] at closed
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ nonempty
    have pass := expanded_every_row_admitted uniform expands ht hw
    have fail := List.all_eq_true.mp check w hw
    simp [plan,pass] at fail
  obtain ⟨m,model,_⟩ := expanded_anchor_extends uniform expands (base := ∅)
    (by simp) (by simp) (a := fun _ => false) (by simp [Coloring])
  have already : XORSAT.solve plan.1 = true :=
    (XORSAT.solve_eq_true_iff _).mpr ⟨inflate m,compiled_model uniform model⟩
  have width : SharedSelectors.widthCheck (encode es) = true :=
    List.all_eq_true.mpr (fun _ h => decide_eq_true ((uniform_encode _ uniform _ h).1.le))
  simp only [attempt,tryPrepared,width,ite_true,← show plan = prepare
    (SharedSelectors.compile (encode es)) from rfl,← show ts = ScopePairLift.lift
      (ScopeConsistency.tables (encode es)) from rfl,already,all,Bool.false_eq_true,ite_false]

theorem sparse_attempt_incomplete :
    ∃ f : CNF Nat, (∀ r ∈ f, r.length = 3) ∧ ¬ f.Satisfiable ∧ attempt f = none := by
  obtain ⟨es,uniform,expands,bad⟩ := SparseConstruction.exists_expanding_uncolorable 4
  refine ⟨encode es,fun r used => (uniform_encode _ uniform r used).1,?_,
    expanded_attempt_declines uniform expands⟩
  rintro ⟨a,ha⟩
  exact bad ⟨a,eval_encode.mp ha⟩

end CanonicalResidual.NAE.QuadraticMoments.PinCheck
