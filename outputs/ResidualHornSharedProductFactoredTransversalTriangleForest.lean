import ResidualHornSharedProductFactoredTransversalTriangleProjectionReplay

/-! A leaf sends three feasibility bits to its parent. The pending table
    shares those bits across all choices farther up the forest. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 4600000

abbrev Mask := Bool × (Bool × Bool)
abbrev PlanRow := Nat × Option Nat
abbrev Plan := List PlanRow
abbrev Table := List (Nat × Mask)

def groups (s : Plan) : List Nat := s.map Prod.fst

def Ordered : Plan → Prop
  | [] => True
  | e::rest =>
    e.1 ∉ groups rest ∧ (∀ u, e.2 = some u → u ∈ groups rest) ∧ Ordered rest

def bit (m : Mask) : Nat → Bool
  | 0 => m.1
  | 1 => m.2.1
  | 2 => m.2.2
  | _ => false

def lookup (t : Table) (v : Nat) : Mask :=
  ((t.find? fun p => p.1 == v).getD (v,(false,false,false))).2

def compatible (g : Fans.Graph) (v j u k : Nat) : Bool :=
  !Fans.adjacent g (slot v j) (slot u k)

def possible (m : Mask) : Bool := m.1 || m.2.1 || m.2.2

def supports (g : Fans.Graph) (v u : Nat) (m : Mask) (k : Nat) : Bool :=
  (m.1 && compatible g v 0 u k) || (m.2.1 && compatible g v 1 u k) ||
  (m.2.2 && compatible g v 2 u k)

def propagate (g : Fans.Graph) (v u : Nat) (child parent : Mask) : Mask :=
  (parent.1 && supports g v u child 0,
   parent.2.1 && supports g v u child 1,
   parent.2.2 && supports g v u child 2)

def advance (g : Fans.Graph) (e : PlanRow) (t : Table) : Option Table :=
  match e.2 with
  | none => if possible (lookup t e.1) then some t else none
  | some u => some ((u,propagate g e.1 u (lookup t e.1) (lookup t u)) :: t)

def run (g : Fans.Graph) (s : Plan) (t : Table) : Bool :=
  (s.foldl (fun current e => current.bind (advance g e)) (some t)).isSome

def Models (g : Fans.Graph) (s : Plan) (t : Table) (c : Nat → Nat) : Prop :=
  ∀ e ∈ s, bit (lookup t e.1) (c e.1) = true ∧
    ∀ u, e.2 = some u → compatible g e.1 (c e.1) u (c u) = true

theorem bit_in_range {m : Mask} {j : Nat} (hit : bit m j = true) : j < 3 := by
  cases j with
  | zero => decide
  | succ j =>
    cases j with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ j => simp [bit] at hit

theorem possible_exact (m : Mask) : possible m = true ↔ ∃ j,bit m j = true := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨j,h⟩
    have bound := bit_in_range h
    have which : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases which with rfl | rfl | rfl
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl h)))
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr h)))
    · exact Bool.or_eq_true_iff.mpr (.inr h)

theorem supports_exact (g : Fans.Graph) (v u : Nat) (m : Mask) (k : Nat) :
    supports g v u m k = true ↔ ∃ j,bit m j = true ∧ compatible g v j u k = true := by
  constructor
  · intro h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨0,Bool.and_eq_true_iff.mp h⟩
      · exact ⟨1,Bool.and_eq_true_iff.mp h⟩
    · exact ⟨2,Bool.and_eq_true_iff.mp h⟩
  · rintro ⟨j,b,o⟩
    have small := bit_in_range b
    have which : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases which with rfl | rfl | rfl
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨b,o⟩))))
    · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨b,o⟩))))
    · exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨b,o⟩))

theorem propagate_exact (g : Fans.Graph) (v u : Nat) (child parent : Mask) (k : Nat) :
    bit (propagate g v u child parent) k = true ↔
      bit parent k = true ∧ ∃ j,bit child j = true ∧ compatible g v j u k = true := by
  cases k with
  | zero => simp only [propagate,bit,Bool.and_eq_true,supports_exact]
  | succ k =>
    cases k with
    | zero => simp only [propagate,bit,Bool.and_eq_true,supports_exact]
    | succ k =>
      cases k with
      | zero => simp only [propagate,bit,Bool.and_eq_true,supports_exact]
      | succ k => simp [bit]

theorem lookup_cons (t : Table) (x v : Nat) (m : Mask) :
    lookup ((x,m)::t) v = if v = x then m else lookup t v := by
  by_cases same : v = x
  · subst v; simp [lookup]
  · simp [lookup,same,Ne.symm same]

theorem parent_in_groups {s : Plan} (order : Ordered s) {e : PlanRow} (used : e ∈ s)
    {u : Nat} (parent : e.2 = some u) : u ∈ groups s := by
  induction s with
  | nil => exact (List.not_mem_nil used).elim
  | cons h s ih =>
    rcases List.mem_cons.mp used with rfl | tail
    · exact List.mem_cons_of_mem _ (order.2.1 u parent)
    · exact List.mem_cons_of_mem _ (ih order.2.2 tail)

theorem model_agrees {g : Fans.Graph} {s : Plan} {t : Table} (order : Ordered s)
    {a w : Nat → Nat} (same : ∀ v ∈ groups s,a v = w v) : Models g s t a ↔ Models g s t w := by
  have laws (e : PlanRow) (used : e ∈ s) : a e.1 = w e.1 :=
    same e.1 (List.mem_map_of_mem used)
  constructor <;> intro on e used
  · obtain ⟨allowed,edges⟩ := on e used
    refine ⟨(laws e used) ▸ allowed,fun p hp => ?_⟩
    rw [← laws e used,← same p (parent_in_groups order used hp)]
    exact edges p hp
  · obtain ⟨allowed,edges⟩ := on e used
    refine ⟨(laws e used).symm ▸ allowed,fun p hp => ?_⟩
    rw [laws e used,same p (parent_in_groups order used hp)]
    exact edges p hp

private theorem cons_model {g : Fans.Graph} {e : PlanRow} {s : Plan} {t : Table} {a : Nat → Nat} :
    Models g (e::s) t a ↔
      (bit (lookup t e.1) (a e.1) = true ∧
        (∀ u, e.2 = some u → compatible g e.1 (a e.1) u (a u) = true)) ∧ Models g s t a := by
  unfold Models
  exact List.forall_mem_cons

theorem advance_exact {g : Fans.Graph} {e : PlanRow} {s : Plan} {t : Table}
    (order : Ordered (e::s)) :
    (∃ a,Models g (e::s) t a) ↔ ∃ new,advance g e t = some new ∧ ∃ a,Models g s new a := by
  let x := e.1
  have notTail : x ∉ groups s := order.1
  have tailOrder : Ordered s := order.2.2
  have amend (a : Nat → Nat) (j : Nat) :
      ∀ v ∈ groups s,(if v = x then j else a v) = a v :=
    fun v hv => ite_eq_right (fun (eq : v = x) => notTail (eq ▸ hv))
  cases up : e.2 with
  | none =>
    constructor
    · rintro ⟨a,on⟩
      obtain ⟨head,r⟩ := cons_model.mp on
      have yes := (possible_exact _).mpr ⟨a x,head.1⟩
      exact ⟨t,by simp [advance,up,yes],a,r⟩
    · rintro ⟨new,hit,a,on⟩
      have exactOutput :
          (if possible (lookup t x) then some t else none) = some new := by
        simpa only [advance,up] using hit
      by_cases yes : possible (lookup t x) = true
      · have eq : t = new := by simpa only [yes,ite_true,Option.some.injEq] using exactOutput
        subst new
        obtain ⟨j,b⟩ := (possible_exact _).mp yes
        let w (v : Nat) := if v = x then j else a v
        have wx : w x = j := ite_eq_left rfl
        refine ⟨w,cons_model.mpr ⟨⟨?_,?_⟩,(model_agrees tailOrder (amend a j)).mpr on⟩⟩
        · change bit (lookup t x) (w x) = true
          rw [wx]
          exact b
        · intro u impossible
          rw [up] at impossible
          contradiction
      · simp [yes] at exactOutput
  | some p =>
    let new := (p,propagate g x p (lookup t x) (lookup t p)) :: t
    have lineage : p ∈ groups s := order.2.1 p up
    have apart : p ≠ x := fun eq => notTail (eq ▸ lineage)
    have offer : advance g e t = some new := by simp [advance,up,new,x]
    have atParent : lookup new p = propagate g x p (lookup t x) (lookup t p) := by
      simp [new,lookup_cons]
    have elsewhere (v : Nat) (different : v ≠ p) : lookup new v = lookup t v := by
      simp [new,lookup_cons,different]
    constructor
    · rintro ⟨a,on⟩
      obtain ⟨head,r⟩ := cons_model.mp on
      refine ⟨new,offer,a,fun row used => ?_⟩
      obtain ⟨bitOld,arcs⟩ := r row used
      refine ⟨?_,arcs⟩
      by_cases same : row.1 = p
      · rw [same,atParent,propagate_exact]
        rw [same] at bitOld
        exact ⟨bitOld,a x,head.1,head.2 p up⟩
      · simpa only [elsewhere _ same] using bitOld
    · rintro ⟨out,hit,a,on⟩
      have outEq : new = out := Option.some.inj (offer.symm.trans hit)
      subst out
      obtain ⟨pRow,pIn,pLabel⟩ := List.mem_map.mp lineage
      have freshBit := (on pRow pIn).1
      rw [pLabel,atParent,propagate_exact] at freshBit
      obtain ⟨_,j,jOn,ok⟩ := freshBit
      let w (v : Nat) := if v = x then j else a v
      have stays : ∀ v ∈ groups s,w v = a v := amend a j
      have clean : Models g s t a := by
        intro row used
        obtain ⟨fresh,arcs⟩ := on row used
        have old : bit (lookup t row.1) (a row.1) = true := by
          by_cases eq : row.1 = p
          · rw [eq,atParent,propagate_exact] at fresh
            simpa only [eq] using fresh.1
          · exact (elsewhere _ eq) ▸ fresh
        exact ⟨old,arcs⟩
      refine ⟨w,cons_model.mpr ⟨⟨?_,?_⟩,(model_agrees tailOrder stays).mpr clean⟩⟩
      · change bit (lookup t x) (w x) = true
        rw [show w x = j from ite_eq_left rfl]
        exact jOn
      · intro u parent
        have eq : p = u := Option.some.inj (up.symm.trans parent)
        subst u
        change compatible g x (w x) p (w p) = true
        rw [show w x = j from ite_eq_left rfl,stays p lineage]
        exact ok

theorem run_exact {g : Fans.Graph} {s : Plan} (order : Ordered s) (t : Table) :
    run g s t = true ↔ ∃ a,Models g s t a := by
  have dead (s : Plan) :
      s.foldl (fun acc e => Option.bind acc (advance g e)) (none : Option Table) = none := by
    induction s with
    | nil => rfl
    | cons e s ih => exact ih
  induction s generalizing t with
  | nil =>
    simp only [run,List.foldl_nil,Option.isSome_some,true_iff]
    exact ⟨fun _ => 0,by intro e he; exact (List.not_mem_nil he).elim⟩
  | cons e s ih =>
    rw [advance_exact order]
    cases hit : advance g e t with
    | none => simp [run,hit,dead]
    | some out =>
      have same : run g (e::s) t = run g s out := by
        simp only [run,List.foldl_cons,Option.bind_some,hit]
      rw [same]
      refine (ih order.2.2 out).trans ⟨fun h => ⟨out,rfl,h⟩,?_⟩
      rintro ⟨new,eq,h⟩
      obtain rfl := Option.some.inj eq
      exact h

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection.Forest
