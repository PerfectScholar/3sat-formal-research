import ResidualAffinePhaseMaskGramDifferenceBarrier

/-! Recompute each residual on its current envelope from the original signed
table. At a noninitial equal envelope both Boolean sides span that envelope. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open Cofactor (Assignment)

def BooleanTable (ts : Table) : Prop :=
  ∀ a, value a ts = 0 ∨ value a ts = 1

def region (ts : Table) (ambient : Equations) (flip : Bool) : Table :=
  let inside := Support.masked (ts,ambient)
  if flip then defect (inside,(ambient,1)) else inside

theorem region_on (ts : Table) {P : Equations} (flip : Bool) {a : Assignment}
    (on : P.Holds a) :
    value a (region ts P flip) = if flip then 1 - value a ts else value a ts := by
  classical
  cases flip
  · simp [region,Support.masked_value,indicator,on]
  · simp [region,defect_value,Support.masked_value,indicator,on]

theorem region_off (ts : Table) {P : Equations} (flip : Bool) {a : Assignment}
    (off : ¬ P.Holds a) : value a (region ts P flip) = 0 := by
  classical
  cases flip
  · simp [region,Support.masked_value,indicator,off]
  · simp [region,defect_value,Support.masked_value,indicator,off]

theorem boolean_region {ts : Table} (input : BooleanTable ts) (P : Equations) (flip : Bool) :
    BooleanTable (region ts P flip) := by
  intro a
  by_cases on : P.Holds a
  · rw [region_on ts flip on]
    rcases input a with z | o
    · cases flip <;> simp [z]
    · cases flip <;> simp [o]
  · exact Or.inl (region_off ts flip on)

theorem hull_inside {ts : Table} {P H : Equations} {flip : Bool}
    (hit : Support.hull (region ts P flip) = some H) : Nested P H :=
  (Support.hull_exact hit).2.1 P fun _ nz => by
    by_contra off
    exact nz (region_off ts flip off)

theorem complement_on {ts : Table} {P H : Equations} {flip : Bool} {a : Assignment}
    (inside : Nested P H) (on : H.Holds a) :
    value a (region ts P flip) + value a (region ts H (!flip)) = 1 := by
  rw [region_on ts flip (inside a on),region_on ts (!flip) on]
  cases flip <;> simp

theorem region_split {ts : Table} {P H : Equations} {flip : Bool}
    (hit : Support.hull (region ts P flip) = some H) (a : Assignment) :
    value a (region ts P flip) = indicator H a - value a (region ts H (!flip)) := by
  classical
  by_cases on : H.Holds a
  · have eq := complement_on (ts := ts) (flip := flip) (hull_inside hit) on
    simp only [indicator,on,ite_true]
    omega
  · have zero : value a (region ts P flip) = 0 := by
      by_contra nz
      exact on ((Support.hull_exact hit).1 a nz)
    simp [indicator,on,zero,region_off ts (!flip) on]

theorem hull_spans_previous {ts : Table} {P H : Equations} {flip : Bool}
    (hit : Support.hull (region ts P flip) = some H) :
    Spans H (fun a => value a (region ts H flip) ≠ 0) := by
  obtain ⟨closed,least,_⟩ := Support.hull_exact hit
  intro F contains
  apply least F
  intro a nz
  have on : H.Holds a := closed a nz
  exact contains a on (by
    change value a (region ts H flip) ≠ 0
    rw [region_on ts flip on,← region_on ts flip (hull_inside hit a on)]
    exact nz)

theorem opposed_on {ts : Table} (input : BooleanTable ts) {H : Equations}
    (flip : Bool) {a : Assignment} (on : H.Holds a) :
    (value a (region ts H (!flip)) ≠ 0) ↔ ¬ value a (region ts H flip) ≠ 0 := by
  have eq := complement_on (ts := ts) (flip := flip) (fun _ h => h) on
  rcases boolean_region input H flip a with zero | one <;> omega

def Represents (ts : Table) (P : Equations) (flip : Bool) (levels : List Equations) : Prop :=
  ∀ a, P.Holds a → (alternates levels a ↔ value a (region ts P flip) ≠ 0)

theorem descend_representation {ts : Table} {P H F : Equations} {flip : Bool}
    {levels : List Equations} (input : BooleanTable ts)
    (hit : Support.hull (region ts P flip) = some H)
    (rep : Represents ts P flip (F::levels)) :
    Represents ts H (!flip) levels := by
  have inside := hull_inside hit
  have inFirst : Nested F H := (Support.hull_exact hit).2.1 F fun a nz =>
    ((rep a (inside a ((Support.hull_exact hit).1 a nz))).mpr nz).1
  intro a on
  have old : ¬ alternates levels a ↔ value a (region ts H flip) ≠ 0 := by
    have atA := rep a (inside a on)
    simpa [alternates,inFirst a on,region_on ts flip on,region_on ts flip (inside a on)] using atA
  rw [opposed_on input flip on]
  tauto

theorem equal_stalls {ts : Table} {P H : Equations} {flip : Bool}
    (input : BooleanTable ts)
    (previous : Spans P (fun a => value a (region ts P (!flip)) ≠ 0))
    (hit : Support.hull (region ts P flip) = some H) (eq : same H P = true)
    (levels : List Equations) : ¬ Represents ts P flip levels := by
  obtain ⟨closed,least,live⟩ := Support.hull_exact hit
  have contain := (same_exact H P).mp eq
  apply alternating_barrier (H := P) (S := fun a => value a (region ts P flip) ≠ 0)
    (by obtain ⟨a,on⟩ := live; exact ⟨a,(contain a).mp on⟩) levels
  · intro F includes a on
    apply least F (fun x nz => includes x ((contain x).mp (closed x nz)) nz) a
    exact (contain a).mpr on
  · intro F includes
    exact previous F fun a on nz => includes a on ((opposed_on input flip on).mp nz)

/-- The initial envelope is admitted even when it is the whole universe.
    Later equality is a certified stall. At fuel zero only a zero residual
    can finish. -/
def collect (ts : Table) : Nat → Equations → Bool → Bool → Option (List Equations)
  | 0,P,flip,_ =>
    match Support.hull (region ts P flip) with
    | none => some []
    | some _ => none
  | n+1,P,flip,initial =>
    match Support.hull (region ts P flip) with
    | none => some []
    | some H =>
      if !initial && same H P then none
      else (collect ts n H (!flip) false).map (H :: ·)

theorem collect_exact {ts : Table} {n : Nat} {P : Equations} {flip initial : Bool}
    {levels : List Equations} (input : BooleanTable ts)
    (hit : collect ts n P flip initial = some levels) : Represents ts P flip levels := by
  induction n generalizing P flip initial levels with
  | zero =>
    cases h : Support.hull (region ts P flip) with
    | none =>
      have e : levels = [] := by simpa [collect,h,eq_comm] using hit
      intro a _
      simp [e,alternates,(Support.hull_none _).mp h a]
    | some H => simp [collect,h] at hit
  | succ n ih =>
    cases h : Support.hull (region ts P flip) with
    | none =>
      have e : levels = [] := by simpa [collect,h,eq_comm] using hit
      intro a _
      simp [e,alternates,(Support.hull_none _).mp h a]
    | some H =>
      by_cases stall : (!initial && same H P) = true
      · simp [collect,h,stall] at hit
      · obtain ⟨tail,found,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [collect,h,stall] using hit)
        have rest := ih found
        intro a _
        by_cases on : H.Holds a
        · rw [alternates,and_iff_right on,rest a on,opposed_on input flip on]
          have inside := hull_inside h a on
          rw [region_on ts flip on,region_on ts flip inside]
          tauto
        · have z : value a (region ts P flip) = 0 := by
            by_contra nz
            exact on ((Support.hull_exact h).1 a nz)
          simp [alternates,on,z]

theorem collect_complete {ts : Table} {n : Nat} {P : Equations} {flip initial : Bool}
    {levels : List Equations} (input : BooleanTable ts) (room : levels.length ≤ n)
    (previous : initial = false → Spans P (fun a => value a (region ts P (!flip)) ≠ 0))
    (rep : Represents ts P flip levels) :
    ∃ found, collect ts n P flip initial = some found := by
  induction n generalizing P flip initial levels with
  | zero =>
    have empty : levels = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero room)
    have h : Support.hull (region ts P flip) = none := (Support.hull_none _).mpr (by
      intro a
      by_cases on : P.Holds a
      · simpa [empty,alternates] using (rep a on).symm
      · exact region_off ts flip on)
    exact ⟨[],by simp [collect,h]⟩
  | succ n ih =>
    cases h : Support.hull (region ts P flip) with
    | none => exact ⟨[],by simp [collect,h]⟩
    | some H =>
      have noStall : (!initial && same H P) ≠ true := by
        intro stall
        have parts := Bool.and_eq_true_iff.mp stall
        exact equal_stalls input (previous (by simpa using parts.1)) h parts.2 levels rep
      cases levels with
      | nil =>
        have zero : ∀ a, value a (region ts P flip) = 0 := by
          intro x
          by_cases fit : P.Holds x
          · simpa [alternates] using (rep x fit).symm
          · exact region_off ts flip fit
        simp [(Support.hull_none _).mpr zero] at h
      | cons F tail =>
        have tail_room : tail.length ≤ n := by simpa using room
        have span : Spans H (fun a => value a (region ts H (!(!flip))) ≠ 0) := by
          simpa using hull_spans_previous h
        obtain ⟨found,ok⟩ := ih (initial := false) tail_room (fun _ => span)
          (descend_representation input h rep)
        exact ⟨H::found,by simp [collect,h,noStall,ok]⟩

theorem collect_length {ts : Table} {n : Nat} {P : Equations} {flip initial : Bool}
    {xs : List Equations} (hit : collect ts n P flip initial = some xs) : xs.length ≤ n := by
  induction n generalizing P flip initial xs with
  | zero =>
    cases h : Support.hull (region ts P flip) <;> simp_all [collect]
  | succ n ih =>
    cases h : Support.hull (region ts P flip) with
    | none => simp_all [collect]
    | some H =>
      by_cases stall : (!initial && same H P) = true
      · simp [collect,h,stall] at hit
      · obtain ⟨tail,ok,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [collect,h,stall] using hit)
        exact Nat.succ_le_succ (ih ok)

theorem collect_hits_unique {ts : Table} {n m : Nat} {P : Equations} {flip initial : Bool}
    {xs ys : List Equations} (left : collect ts n P flip initial = some xs)
    (right : collect ts m P flip initial = some ys) : xs = ys := by
  induction n generalizing m P flip initial xs ys with
  | zero =>
    cases h : Support.hull (region ts P flip) with
    | none => cases m <;> simp_all [collect]
    | some H => simp [collect,h] at left
  | succ n ih =>
    cases h : Support.hull (region ts P flip) with
    | none => cases m <;> simp_all [collect]
    | some H =>
      cases m with
      | zero => simp [collect,h] at right
      | succ m =>
        by_cases stall : (!initial && same H P) = true
        · simp [collect,h,stall] at left
        · obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [collect,h,stall] using left)
          obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp (by simpa [collect,h,stall] using right)
          rw [ih ha hb]

def recognize (ts : Table) (fuel : Nat) : Option (List Equations) :=
  collect ts fuel [] false true

theorem recognizes {ts : Table} {fuel : Nat} {levels : List Equations} (input : BooleanTable ts)
    (hit : recognize ts fuel = some levels) :
    ∀ a, alternates levels a ↔ value a ts ≠ 0 := by
  intro a
  have on : AffineSystem.Holds ([] : Equations) a := by simp [AffineSystem.Holds]
  simpa [region_on ts false on] using (collect_exact input hit a on)

theorem finds {ts : Table} {fuel : Nat} (input : BooleanTable ts)
    {levels : List Equations} (room : levels.length ≤ fuel)
    (rep : ∀ a, alternates levels a ↔ value a ts ≠ 0) :
    ∃ found, recognize ts fuel = some found := by
  refine collect_complete input room (by simp) ?_
  intro a on
  simpa [region_on ts false on] using rep a

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
