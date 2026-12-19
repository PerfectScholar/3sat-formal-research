import ResidualNAEQuadraticCliquePairSummary

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary

open Iteration (evalInteger)
open ComponentMinimum (Tagged groups piece)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table lookup expand rep)

set_option maxHeartbeats 3200000

abbrev Ports := Nat × Nat × Nat
abbrev State := Bool × Bool

def Ordered (p : Ports) : Prop := p.1 < p.2.1 ∧ p.2.1 < p.2.2

def relative (p : Ports) (a : Nat → Bool) : State :=
  (a p.1 ^^ a p.2.1,a p.1 ^^ a p.2.2)

def IsConditionalMinimum (p : Ports) (s : State) (xs : List Coupling) (m : Int) : Prop :=
  (∃ a, relative p a = s ∧ evalInteger xs a = m) ∧ ∀ a, relative p a = s → m ≤ evalInteger xs a

def identification (p : Ports) (s : State) : Table := [(p.2.1,(p.1,s.1)),(p.2.2,(p.1,s.2))]

def conditioned (p : Ports) (s : State) (xs : List Coupling) : Energy :=
  Budget.transport (identification p s) (0,xs)

private theorem expand_first {p : Ports} {s : State} (h : Ordered p) (a : Nat → Bool) :
    expand (identification p s) a p.1 = a p.1 := by
  have xy := Nat.ne_of_gt h.1
  have xz := Nat.ne_of_gt (h.1.trans h.2)
  simp [expand,lookup,identification,xy,xz]

private theorem expand_second (p : Ports) (s : State) (a : Nat → Bool) :
    expand (identification p s) a p.2.1 = (a p.1 ^^ s.1) := by
  simp [expand,lookup,identification]

private theorem expand_third {p : Ports} {s : State} (h : Ordered p) (a : Nat → Bool) :
    expand (identification p s) a p.2.2 = (a p.1 ^^ s.2) := by
  simp [expand,lookup,identification,Nat.ne_of_lt h.2]

private theorem expand_relative {p : Ports} {s : State} (h : Ordered p) (a : Nat → Bool) :
    relative p (expand (identification p s) a) = s := by
  unfold relative
  rw [expand_first h,expand_second,expand_third h]
  rcases s with ⟨x,y⟩
  cases a p.1 <;> cases x <;> cases y <;> rfl

private theorem expand_fixed {p : Ports} {s : State} {a : Nat → Bool} (h : Ordered p) (state : relative p a = s) :
    expand (identification p s) a = a := by
  funext v
  by_cases y : v = p.2.1
  · rw [y,expand_second,← state]
    unfold relative
    cases a p.1 <;> cases a p.2.1 <;> rfl
  · by_cases z : v = p.2.2
    · rw [z,expand_third h,← state]
      unfold relative
      cases a p.1 <;> cases a p.2.2 <;> rfl
    · simp [expand,lookup,identification,Ne.symm y,Ne.symm z]

def localCost (clauses : Nat) (p : Ports) (s : State) (xs : List Coupling) : Option Int :=
  let c := conditioned p s xs
  (Articulation.minimum clauses c.2).map (· - c.1)

theorem local_cost_exact {clauses : Nat} {p : Ports} (ordered : Ordered p) {s : State} {xs : List Coupling} {v : Int}
    (answer : localCost clauses p s xs = some v) : IsConditionalMinimum p s xs v := by
  let c := conditioned p s xs
  change (Articulation.minimum clauses c.2).map (· - c.1) = some v at answer
  cases got : Articulation.minimum clauses c.2 with
  | none => simp [got] at answer
  | some k =>
    have hv : k - c.1 = v := by simpa only [got,Option.map_some,Option.some.injEq] using answer
    have canon : Fixed.Canonical c.2 := Fixed.transport_canonical ..
    obtain ⟨⟨a,exactA⟩,lower⟩ := Articulation.minimum_exact canon got
    have exactValue (w : Nat → Bool) : evalInteger xs (expand (identification p s) w) = evalInteger c.2 w - c.1 :=
      PairBoundary.transported_value (identification p s) xs w
    refine ⟨⟨expand (identification p s) a,expand_relative ordered a,by rw [exactValue,exactA,hv]⟩,?_⟩
    intro b hb
    have read := exactValue b
    rw [expand_fixed ordered hb] at read
    have bound := lower b
    omega

def internal (p : Ports) (v : Nat) : Bool := (v != p.1) && (v != p.2.1) && (v != p.2.2)

private theorem internal_spec (p : Ports) (v : Nat) :
    internal p v = true ↔ v ≠ p.1 ∧ v ≠ p.2.1 ∧ v ≠ p.2.2 := by
  simp [internal, Bool.and_eq_true,bne_iff_ne,and_assoc]

def outside (p : Ports) (xs : List Coupling) : List Coupling :=
  xs.filter (fun r => internal p r.1.1 && internal p r.1.2)

abbrev Route := Ports × (List Nat × List Key)

def routing (p : Ports) (xs : List Coupling) : Route :=
  let ys := outside p xs
  (p,liveNames ys,ys.map Prod.fst)

def zone (q : Route) (v : Nat) : Nat := rep q.2.1 q.2.2 v

def owner (q : Route) (r : Coupling) : Nat := zone q (if internal q.1 r.1.1 then r.1.1 else r.1.2)

def tag (q : Route) (xs : List Coupling) : Tagged := xs.map (fun r => (owner q r,r))

def pieces (p : Ports) (xs : List Coupling) : Articulation.Blocks :=
  let ts := tag (routing p xs) xs
  (groups ts).map (piece ts)

private theorem owner_endpoints {p : Ports} {xs : List Coupling} {r : Coupling} (hr : r ∈ xs) :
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
    (h : r ∈ piece (tag q xs) k) : r ∈ xs ∧ owner q r = k := by
  obtain ⟨entry,hit,rfl⟩ := List.mem_map.mp h
  obtain ⟨tagged,key⟩ := List.mem_filter.mp hit
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp tagged
  exact ⟨hr,beq_iff_eq.mp key⟩

theorem piece_sublist {p : Ports} {xs ys : List Coupling} (hit : ys ∈ pieces p xs) : ys.Sublist xs := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hit
  have keep := (List.filter_sublist (l := tag (routing p xs) xs) (p := fun r => r.1 == k)).map Prod.snd
  simpa [piece,tag,List.map_map,Function.comp_def] using keep

theorem pieces_charge {G : Type} [AddCommMonoid G] (p : Ports) (xs : List Coupling) (w : Coupling → G) :
    ((pieces p xs).map (fun ys => (ys.map w).sum)).sum = (xs.map w).sum := by
  simpa only [pieces,tag,List.map_map,Function.comp_def] using ComponentMinimum.partition_sum (tag (routing p xs) xs) w

theorem eval_pieces (p : Ports) (xs : List Coupling) (a : Nat → Bool) :
    ((pieces p xs).map (fun ys => evalInteger ys a)).sum = evalInteger xs a :=
  pieces_charge p xs (fun r => intSpin (a r.1.1 == a r.1.2) r.2)

private def anchor (p : Ports) (a : Nat → Bool) (v : Nat) : Bool := a v ^^ a p.1

private theorem anchor_value (p : Ports) (a : Nat → Bool) (xs : List Coupling) :
    evalInteger xs (anchor p a) = evalInteger xs a := by
  unfold evalInteger
  congr 1
  apply List.map_congr_left
  intro r _
  have next (x y t : Bool) : ((x ^^ t) == (y ^^ t)) = (x == y) := by cases x <;> cases y <;> cases t <;> rfl
  simp only [anchor,next]

private theorem anchor_first (p : Ports) (a : Nat → Bool) : anchor p a p.1 = false := by
  unfold anchor
  cases a p.1 <;> rfl

private theorem anchor_second (p : Ports) (a : Nat → Bool) : anchor p a p.2.1 = (relative p a).1 := by
  unfold anchor relative
  cases a p.1 <;> cases a p.2.1 <;> rfl

private theorem anchor_third (p : Ports) (a : Nat → Bool) : anchor p a p.2.2 = (relative p a).2 := by
  unfold anchor relative
  cases a p.1 <;> cases a p.2.2 <;> rfl

theorem realize_piece_values {p : Ports} (ordered : Ordered p) {xs : List Coupling} {s : State}
    {cost : List Coupling → Int} (h : ∀ ys ∈ pieces p xs, ∃ a, relative p a = s ∧ evalInteger ys a = cost ys) :
    ∃ a, relative p a = s ∧ evalInteger xs a = ((pieces p xs).map cost).sum := by
  classical
  let q := routing p xs
  let ts := tag q xs
  let ks := groups ts
  have each (k : Nat) (hk : k ∈ ks) : ∃ a, relative p a = s ∧ evalInteger (piece ts k) a = cost (piece ts k) :=
    h _ (List.mem_map_of_mem hk)
  let model (k : Nat) := if hk : k ∈ ks then (each k hk).choose else fun _ => false
  have data (k : Nat) (hk : k ∈ ks) : relative p (model k) = s ∧ evalInteger (piece ts k) (model k) = cost (piece ts k) := by
    simpa only [model,dite_eq_left hk] using (each k hk).choose_spec
  let joined (v : Nat) := if v = p.1 then false else if v = p.2.1 then s.1 else if v = p.2.2 then s.2
    else anchor p (model (zone q v)) v
  have yx := Nat.ne_of_gt ordered.1
  have zx := Nat.ne_of_gt (ordered.1.trans ordered.2)
  have zy := Nat.ne_of_gt ordered.2
  refine ⟨joined,?_,?_⟩
  · simp [relative,joined,yx,zx,zy]
  · rw [← eval_pieces p xs joined]
    simp only [pieces,List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro k hk
    rw [← (data k hk).2,← anchor_value p (model k) (piece ts k)]
    unfold evalInteger
    congr 1
    apply List.map_congr_left
    intro r hr
    obtain ⟨source,known⟩ := part_source hr
    have ends := owner_endpoints (p := p) source
    have agree (v : Nat) (located : internal p v = true → zone q v = owner q r) :
        joined v = anchor p (model k) v := by
      by_cases first : v = p.1
      · simp [joined,first,anchor_first]
      · by_cases second : v = p.2.1
        · simp [joined,second,yx,anchor_second,(data k hk).1]
        · by_cases third : v = p.2.2
          · simp [joined,third,zx,zy,anchor_third,(data k hk).1]
          · have zoneEq := (located ((internal_spec p v).mpr ⟨first,second,third⟩)).trans known
            simp [joined,first,second,third,zoneEq]
    rw [agree _ ends.1,agree _ ends.2]

#print axioms local_cost_exact
#print axioms pieces_charge
#print axioms realize_piece_values

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary
