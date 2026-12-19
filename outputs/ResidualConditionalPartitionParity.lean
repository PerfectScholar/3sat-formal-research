import ResidualAlternatingCycleParityHull

/-! A signed partition describes each phase by one Boolean value per block.
The same affine row holds in both phases precisely when its mask has even
multiplicity in each block of both partitions and its two phase constants agree. -/
namespace CanonicalResidual.ConditionalPartitionParity

open Cslib.Logic.PL

abbrev Assignment := Nat → Bool
abbrev Row := AffineEquation Nat
abbrev Cell := Nat × (Nat × Bool)
abbrev Chart := Nat × (Bool × List Cell)
abbrev Switch := Nat × (List Cell × List Cell)
abbrev Tag := Bool × Nat

def atPhase (s : Switch) (b : Bool) : Chart :=
  (s.1,b,if b then s.2.2 else s.2.1)

def lookup (p : Chart) (v : Nat) : Option Cell := p.2.2.find? (fun c => c.1 == v)

def signal (p : Chart) (v : Nat) : Tag × Bool :=
  match lookup p v with
  | none => ((false,v),false)
  | some c => ((true,c.2.1),c.2.2)

def base (p : Chart) (v : Nat) : Bool :=
  if v == p.1 then p.2.1 else (signal p v).2

def moving (p : Chart) (v : Nat) : Bool := !(v == p.1)

def classAt (p : Chart) (v : Nat) : Tag := (signal p v).1

def move (p : Chart) (t : Tag) (v : Nat) : Bool :=
  moving p v && (classAt p v == t)

def shift (p : Chart) (bits : Tag → Bool) (v : Nat) : Bool :=
  moving p v && bits (classAt p v)

def point (p : Chart) (bits : Tag → Bool) : Assignment :=
  fun v => base p v ^^ shift p bits v

def tally (xs : List Nat) (f : Assignment) : Bool := (xs.map f).sum

def localTest (p : Chart) (r : Row) : Bool :=
  (tally r.vars (base p) == r.rhs) &&
    r.vars.all (fun v => !tally r.vars (move p (classAt p v)))

def check (s : Switch) (r : Row) : Bool :=
  localTest (atPhase s false) r && localTest (atPhase s true) r

private theorem tally_xor (xs : List Nat) (f g : Assignment) :
    tally xs (fun v => f v ^^ g v) = (tally xs f ^^ tally xs g) := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    change (f v ^^ g v) + tally xs (fun w => f w ^^ g w) =
      ((f v + tally xs f) ^^ (g v + tally xs g))
    rw [ih]
    simp only [Bool.add_eq_xor]
    cases f v <;> cases g v <;> cases tally xs f <;> cases tally xs g <;> decide

private theorem tally_zero (xs : List Nat) : tally xs (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    change false + tally xs (fun _ => false) = false
    rw [ih]
    rfl

private theorem tally_congr {xs : List Nat} {f g : Assignment}
    (same : ∀ v ∈ xs,f v = g v) : tally xs f = tally xs g := by
  unfold tally
  rw [List.map_congr_left same]

private theorem shift_even {p : Chart} {xs : List Nat}
    (each : ∀ k : Tag,tally xs (move p k) = false) (bits : Tag → Bool) :
    tally xs (shift p bits) = false := by
  classical
  let active := (xs.map (classAt p)).toFinset
  have cut (s : Finset Tag) : tally xs (shift p (fun k => (decide (k ∈ s)) && bits k)) = false := by
    induction s using Finset.induction_on with
    | empty =>
      rw [← tally_zero xs]
      apply tally_congr
      intro v _
      simp [shift]
    | @insert k s fresh ih =>
      have shift_insert : shift p (fun t => decide (t ∈ insert k s) && bits t) =
          fun v => shift p (fun t => decide (t ∈ s) && bits t) v ^^ (bits k && move p k v) := by
        funext v
        by_cases same : classAt p v = k
        · cases h : moving p v <;> cases b : bits k <;>
            simp [shift,move,same,fresh,h,b]
        · have missed : (classAt p v == k) = false := beq_false_of_ne same
          simp [shift,move,same,missed]
      rw [shift_insert,tally_xor,ih]
      cases b : bits k
      · simpa [b] using tally_zero xs
      · simpa [b] using each k
  rw [← cut active]
  apply tally_congr
  intro v used
  have h : classAt p v ∈ active := by
    exact List.mem_toFinset.mpr (List.mem_map_of_mem used)
  simp [shift,h]

theorem phase_law (p : Chart) (r : Row) :
    (∀ bits : Tag → Bool,r.Holds (point p bits)) ↔
      r.Holds (base p) ∧ ∀ t : Tag,tally r.vars (move p t) = false := by
  constructor
  · intro holds
    have origin : point p (fun _ => false) = base p := by
      funext v
      simp [point,shift]
    have atBase := holds (fun _ => false)
    rw [origin] at atBase
    refine ⟨atBase,fun t => ?_⟩
    have one : r.Holds (point p (fun k => k == t)) := holds _
    change tally r.vars (base p) = r.rhs at atBase
    change tally r.vars (fun v => base p v ^^ move p t v) = r.rhs at one
    rw [tally_xor,atBase] at one
    cases side : r.rhs <;> cases value : tally r.vars (move p t) <;> simp_all
  · rintro ⟨origin,even⟩ bits
    change tally r.vars (base p) = r.rhs at origin
    change tally r.vars (fun v => base p v ^^ shift p bits v) = r.rhs
    rw [tally_xor,origin,shift_even even]
    simp

theorem localTest_exact (p : Chart) (r : Row) :
    localTest p r = true ↔ ∀ bits : Tag → Bool,r.Holds (point p bits) := by
  rw [phase_law]
  simp only [localTest,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.not_eq_true']
  change (r.Holds (base p) ∧ ∀ v ∈ r.vars,tally r.vars (move p (classAt p v)) = false) ↔ _
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,fun v _ => h.2 (classAt p v)⟩⟩
  intro k
  by_cases present : ∃ v ∈ r.vars,classAt p v = k
  · obtain ⟨v,used,rfl⟩ := present
    exact h.2 v used
  · rw [← tally_zero r.vars]
    apply tally_congr
    intro v used
    have away : classAt p v ≠ k := fun yes => present ⟨v,used,yes⟩
    simp [move,away]

theorem check_exact (s : Switch) (r : Row) :
    check s r = true ↔ ∀ (b : Bool) (bits : Tag → Bool), r.Holds (point (atPhase s b) bits) := by
  simp only [check,Bool.and_eq_true,localTest_exact]
  exact ⟨fun h b => by cases b; exact h.1; exact h.2,fun h => ⟨h false,h true⟩⟩

end CanonicalResidual.ConditionalPartitionParity
