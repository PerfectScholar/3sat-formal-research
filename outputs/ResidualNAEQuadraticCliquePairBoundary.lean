import ResidualNAEQuadraticCliqueArticulationSweep
import ResidualNAEQuadraticBudgetMass

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary

open Iteration (evalInteger evalInteger_exact packed_value)
open ComponentMinimum (IsMinimum Tagged groups piece)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table lookup expand rep)

set_option maxHeartbeats 3800000

def relative (p : Key) (a : Nat → Bool) : Bool := a p.1 ^^ a p.2

def IsConditionalMinimum (p : Key) (b : Bool) (xs : List Coupling) (v : Int) : Prop :=
  (∃ a, relative p a = b ∧ evalInteger xs a = v) ∧
    ∀ a, relative p a = b → v ≤ evalInteger xs a

def identification (p : Key) (b : Bool) : Table := [(p.2,(p.1,b))]

def conditioned (p : Key) (b : Bool) (xs : List Coupling) : Energy :=
  Budget.transport (identification p b) (0,xs)

private theorem expand_at_second (p : Key) (b : Bool) (a : Nat → Bool) :
    expand (identification p b) a p.2 = (a p.1 ^^ b) := by
  simp [expand,identification,lookup]

private theorem expand_elsewhere (p : Key) (b : Bool) (a : Nat → Bool) {x : Nat} (off : x ≠ p.2) :
    expand (identification p b) a x = a x := by
  simp [expand,identification,lookup,Ne.symm off]

private theorem expand_relative {p : Key} (apart : p.1 ≠ p.2) (b : Bool) (a : Nat → Bool) :
    relative p (expand (identification p b) a) = b := by
  rw [relative,expand_at_second,expand_elsewhere p b a apart]
  cases a p.1 <;> cases b <;> rfl

private theorem expand_fixed {p : Key} {a : Nat → Bool} {b : Bool} (hit : relative p a = b) :
    expand (identification p b) a = a := by
  funext x
  by_cases hx : x = p.2
  · subst x
    rw [expand_at_second,← hit]
    unfold relative
    cases a p.1 <;> cases a p.2 <;> rfl
  · exact expand_elsewhere p b a hx

theorem transported_value (ps : Table) (xs : List Coupling) (a : Nat → Bool) :
    evalInteger xs (expand ps a) =
      evalInteger (Budget.transport ps (0,xs)).2 a - (Budget.transport ps (0,xs)).1 := by
  let moved := xs.map (Budget.moved ps)
  have shape (t : Term) (ht : t ∈ aggregate moved) : t.1 = [] ∨ t.1.length = 2 := by
    obtain ⟨⟨u,hu,eq⟩,_⟩ := mem_aggregate ht
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
    rw [← eq]
    exact Budget.moved_shape ps r
  have read : value a moved = energyCost (expand ps a) xs := by
    simp only [moved,value,energyCost,List.map_map,Function.comp_def,Budget.moved_read]
  have packed := packed_value a (aggregate moved) shape
  rw [aggregate_exact,read,← evalInteger_exact,← evalInteger_exact] at packed
  change evalInteger xs (expand ps a) = evalInteger (Iteration.pairs (aggregate moved)) a -
    (0 - Batch.weightAt (aggregate moved) [])
  have integer : evalInteger xs (expand ps a) = Batch.weightAt (aggregate moved) [] +
      evalInteger (Iteration.pairs (aggregate moved)) a := by exact_mod_cast packed
  omega

theorem conditioned_value (p : Key) (b : Bool) (xs : List Coupling) (a : Nat → Bool) :
    evalInteger xs (expand (identification p b) a) =
      evalInteger (conditioned p b xs).2 a - (conditioned p b xs).1 :=
  transported_value (identification p b) xs a

theorem conditioned_minimum {p : Key} (apart : p.1 ≠ p.2) {b : Bool} {xs : List Coupling} {m : Int}
    (h : IsMinimum (conditioned p b xs).2 m) :
    IsConditionalMinimum p b xs (m - (conditioned p b xs).1) := by
  obtain ⟨a,ha⟩ := h.1
  refine ⟨⟨expand (identification p b) a,expand_relative apart b a,?_⟩,?_⟩
  · rw [conditioned_value,ha]
  · intro c hc
    have value := conditioned_value p b xs c
    rw [expand_fixed hc] at value
    have lower := h.2 c
    omega

def internal (p : Key) (x : Nat) : Bool := (x != p.1) && (x != p.2)

theorem internal_spec (p : Key) (x : Nat) : internal p x = true ↔ x ≠ p.1 ∧ x ≠ p.2 := by
  simp [internal,Bool.and_eq_true,bne_iff_ne]

def outside (p : Key) (xs : List Coupling) : List Coupling :=
  xs.filter (fun r => internal p r.1.1 && internal p r.1.2)

abbrev Route := Key × (List Nat × List Key)

def routing (p : Key) (xs : List Coupling) : Route :=
  let ys := outside p xs
  (p,liveNames ys,ys.map Prod.fst)

def zone (q : Route) (v : Nat) : Nat := rep q.2.1 q.2.2 v

def owner (q : Route) (r : Coupling) : Nat :=
  zone q (if internal q.1 r.1.1 then r.1.1 else r.1.2)

def tag (q : Route) (xs : List Coupling) : Tagged := xs.map (fun r => (owner q r,r))

def pieces (p : Key) (xs : List Coupling) : Articulation.Blocks :=
  let ts := tag (routing p xs) xs
  (groups ts).map (piece ts)

private theorem owner_endpoints {p : Key} {xs : List Coupling} {r : Coupling} (hr : r ∈ xs) :
    (internal p r.1.1 = true → zone (routing p xs) r.1.1 = owner (routing p xs) r) ∧
      (internal p r.1.2 = true → zone (routing p xs) r.1.2 = owner (routing p xs) r) := by
  let q := routing p xs
  constructor
  · intro h
    change zone q r.1.1 = zone q (if internal p r.1.1 then r.1.1 else r.1.2)
    rw [ite_eq_left h]
  · intro h
    change zone q r.1.2 = zone q (if internal p r.1.1 then r.1.1 else r.1.2)
    by_cases first : internal p r.1.1 = true
    · rw [ite_eq_left first]
      have hit : r ∈ outside p xs := List.mem_filter.mpr ⟨hr,Bool.and_eq_true_iff.mpr ⟨first,h⟩⟩
      exact (ComponentMinimum.same_representative hit).symm
    · rw [ite_eq_right first]

private theorem part_source {q : Route} {xs : List Coupling} {k : Nat} {r : Coupling}
    (used : r ∈ piece (tag q xs) k) : r ∈ xs ∧ owner q r = k := by
  obtain ⟨entry,hit,rfl⟩ := List.mem_map.mp used
  obtain ⟨tagged,key⟩ := List.mem_filter.mp hit
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp tagged
  exact ⟨hr,beq_iff_eq.mp key⟩

theorem piece_sublist {p : Key} {xs ys : List Coupling} (hit : ys ∈ pieces p xs) : ys.Sublist xs := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hit
  have keep := (List.filter_sublist (l := tag (routing p xs) xs) (p := fun r => r.1 == k)).map Prod.snd
  simpa [piece,tag,List.map_map,Function.comp_def] using keep

theorem pieces_charge {G : Type} [AddCommMonoid G] (p : Key) (xs : List Coupling) (cost : Coupling → G) :
    ((pieces p xs).map (fun ys => (ys.map cost).sum)).sum = (xs.map cost).sum := by
  have exactSum := ComponentMinimum.partition_sum (tag (routing p xs) xs) cost
  simpa only [pieces,tag,List.map_map,Function.comp_def] using exactSum

theorem eval_pieces (p : Key) (xs : List Coupling) (a : Nat → Bool) :
    ((pieces p xs).map (fun ys => evalInteger ys a)).sum = evalInteger xs a :=
  pieces_charge p xs (fun r => intSpin (a r.1.1 == a r.1.2) r.2)

private def anchor (p : Key) (a : Nat → Bool) (v : Nat) : Bool := a v ^^ a p.1

private theorem anchor_first (p : Key) (a : Nat → Bool) : anchor p a p.1 = false := by
  unfold anchor
  cases a p.1 <;> rfl

private theorem anchor_second (p : Key) (a : Nat → Bool) : anchor p a p.2 = relative p a := by
  unfold anchor relative
  cases a p.1 <;> cases a p.2 <;> rfl

private theorem anchor_value (p : Key) (a : Nat → Bool) (xs : List Coupling) :
    evalInteger xs (anchor p a) = evalInteger xs a := by
  unfold evalInteger
  congr 1
  apply List.map_congr_left
  intro r _
  have preserves (x y b : Bool) : ((x ^^ b) == (y ^^ b)) = (x == y) := by
    cases x <;> cases y <;> cases b <;> rfl
  dsimp [anchor]
  rw [preserves]

theorem realize_piece_values {p : Key} (apart : p.1 ≠ p.2) {xs : List Coupling} {b : Bool}
    {cost : List Coupling → Int} (each : ∀ ys ∈ pieces p xs, ∃ a, relative p a = b ∧ evalInteger ys a = cost ys) :
    ∃ a, relative p a = b ∧ evalInteger xs a = ((pieces p xs).map cost).sum := by
  classical
  let q := routing p xs
  let ts := tag q xs
  let ks := groups ts
  have localValue (k : Nat) (hk : k ∈ ks) : ∃ a, relative p a = b ∧ evalInteger (piece ts k) a = cost (piece ts k) :=
    each _ (List.mem_map_of_mem hk)
  let model (k : Nat) := if hk : k ∈ ks then (localValue k hk).choose else fun _ => false
  have witness (k : Nat) (hk : k ∈ ks) : relative p (model k) = b ∧
      evalInteger (piece ts k) (model k) = cost (piece ts k) := by
    simpa only [model,dite_eq_left hk] using (localValue k hk).choose_spec
  let joined (v : Nat) := if v = p.1 then false else if v = p.2 then b else anchor p (model (zone q v)) v
  have sumForm : ((pieces p xs).map cost).sum = (ks.map (fun k => cost (piece ts k))).sum := by
    simp only [pieces,ks,ts,q,List.map_map,Function.comp_def]
  refine ⟨joined,?_,?_⟩
  · simp [relative,joined,Ne.symm apart]
  · rw [sumForm,← eval_pieces p xs joined]
    simp only [pieces,List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [← (witness k hk).2,← anchor_value p (model k) (piece ts k)]
    unfold evalInteger
    congr 1
    apply List.map_congr_left
    intro r hr
    obtain ⟨source,ownerKey⟩ := part_source hr
    have ends := owner_endpoints (p := p) source
    have agrees (v : Nat) (whereTo : internal p v = true → zone q v = owner q r) :
        joined v = anchor p (model k) v := by
      by_cases first : v = p.1
      · simp [joined,first,anchor_first]
      · by_cases second : v = p.2
        · simp [joined,second,Ne.symm apart,anchor_second,(witness k hk).1]
        · have located := (whereTo ((internal_spec p v).mpr ⟨first,second⟩)).trans ownerKey
          simp [joined,first,second,located]
    rw [agrees _ ends.1,agrees _ ends.2]

theorem conditional_sum {p : Key} (apart : p.1 ≠ p.2) {xs : List Coupling} {b : Bool}
    {cost : List Coupling → Int} (each : ∀ ys ∈ pieces p xs, IsConditionalMinimum p b ys (cost ys)) :
    IsConditionalMinimum p b xs (((pieces p xs).map cost).sum) := by
  refine ⟨realize_piece_values apart (fun ys hy => (each ys hy).1),?_⟩
  intro a ha
  rw [← eval_pieces p xs a]
  exact List.sum_le_sum (fun ys hy => (each ys hy).2 a ha)

theorem minimum_of_two {p : Key} {xs : List Coupling} {u v : Int}
    (same : IsConditionalMinimum p false xs u) (opposite : IsConditionalMinimum p true xs v) :
    IsMinimum xs (min u v) := by
  constructor
  · rcases le_total u v with le | le
    · obtain ⟨a,_,ha⟩ := same.1
      exact ⟨a,ha.trans (min_eq_left le).symm⟩
    · obtain ⟨a,_,ha⟩ := opposite.1
      exact ⟨a,ha.trans (min_eq_right le).symm⟩
  · intro a
    cases bit : relative p a
    · exact (min_le_left ..).trans (same.2 a bit)
    · exact (min_le_right ..).trans (opposite.2 a bit)

#print axioms conditioned_value
#print axioms transported_value
#print axioms conditioned_minimum
#print axioms realize_piece_values
#print axioms conditional_sum
#print axioms minimum_of_two

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PairBoundary
