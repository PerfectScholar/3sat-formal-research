import AffineConditionalSyndromeMatchingAbsorbProjection

namespace BooleanWitnessAlgebra.Conditional.Syndrome.DemandEnvelope

open Cslib Cslib.BitString Cslib.Algorithms.Lean.MaxFlow
open MatchingAbsorb

set_option maxHeartbeats 1900000

abbrev Parities := Bool × Bool

def permits (flags : Parities) (b : Bool) : Bool := if b then flags.2 else flags.1

def mix (a b : Parities) : Parities :=
  ((a.1 && b.1) || (a.2 && b.2), (a.1 && b.2) || (a.2 && b.1))

def report (i : Nat) (row : Options) : Parities :=
  (row.any (fun w => !w.getD i false), row.any (fun w => w.getD i false))

def initial (b : Bool) : Parities := (!b,b)

theorem mix_exact (a b : Parities) (z : Bool) :
    permits (mix a b) z = true ↔
      ∃ x y : Bool, permits a x = true ∧ permits b y = true ∧ x+y=z := by
  rcases a with ⟨a₀,a₁⟩
  rcases b with ⟨b₀,b₁⟩
  cases a₀ <;> cases a₁ <;> cases b₀ <;> cases b₁ <;> cases z <;> decide

theorem report_exact {m : Nat} (i : Fin m) (row : Options) (b : Bool) :
    permits (report i.val row) b = true ↔ ∃ w ∈ row, ofList m w i = b := by
  cases b <;> simp [permits,report,List.any_eq_true,ofList]

def counts (i : Nat) (start : Parities) (rows : Blocks) : Parities :=
  rows.foldl (fun st row => mix st (report i row)) start

theorem counts_exact {m : Nat} (i : Fin m) (start : Parities) (bs : Blocks) (b : Bool) :
    permits (counts i.val start bs) b = true ↔
      ∃ v : Bool, permits start v = true ∧ ∃ w ∈ choices m bs, v+w i = b := by
  induction bs generalizing start with
  | nil =>
    change permits start b = true ↔
      ∃ v : Bool, permits start v = true ∧ ∃ w : Word m, w = 0 ∧ v+w i = b
    simp
  | cons row rest ih =>
    change permits (counts i.val (mix start (report i.val row)) rest) b = true ↔ _
    rw [ih]
    constructor
    · rintro ⟨u,ok,w,hw,done⟩
      obtain ⟨v,c,hv,hc,rfl⟩ := (mix_exact _ _ _).mp ok
      obtain ⟨p,hp,read⟩ := (report_exact i row c).mp hc
      refine ⟨v,hv,_,⟨p,hp,w,hw,rfl⟩,?_⟩
      simpa only [Pi.add_apply,read,← add_assoc] using done
    · rintro ⟨v,hv,_,⟨p,hp,w,hw,rfl⟩,done⟩
      refine ⟨v+ofList m p i,(mix_exact _ _ _).mpr ⟨v,_,hv,(report_exact i row _).mpr ⟨p,hp,rfl⟩,rfl⟩,w,hw,?_⟩
      simpa only [Pi.add_apply,add_assoc] using done

def parityAt (q : Instance) (i : Nat) : Parities :=
  counts i (initial (q.1.getD i false)) (MixedMatching.exceptional q)

theorem parityAt_exact (q : Instance) (i : Fin q.1.length) (b : Bool) :
    permits (parityAt q i.val) b = true ↔
      ∃ s ∈ choices q.1.length (MixedMatching.exceptional q),
        (s+ofList q.1.length q.1) i = b := by
  have initial_exact (a v : Bool) : permits (initial a) v = true ↔ v = a := by
    cases a <;> cases v <;> decide
  unfold parityAt
  rw [counts_exact]
  simp only [initial_exact,exists_eq_left,Pi.add_apply,ofList]
  simp only [add_comm]

def lower (q : Instance) : Bits :=
  (List.range q.1.length).map (fun i => !(parityAt q i).1)

def upper (q : Instance) : Bits :=
  (List.range q.1.length).map (fun i => (parityAt q i).2)

@[simp] theorem lower_length (q : Instance) : (lower q).length = q.1.length := by simp [lower]
@[simp] theorem upper_length (q : Instance) : (upper q).length = q.1.length := by simp [upper]

theorem lower_read (q : Instance) (i : Fin q.1.length) :
    ofList q.1.length (lower q) i = !(parityAt q i.val).1 := by
  rw [ofList,List.getD_eq_getElem _ _ (by simp)]
  simp only [lower,List.getElem_map,List.getElem_range]

theorem upper_read (q : Instance) (i : Fin q.1.length) :
    ofList q.1.length (upper q) i = (parityAt q i.val).2 := by
  rw [ofList,List.getD_eq_getElem _ _ (by simp)]
  simp only [upper,List.getElem_map,List.getElem_range]

theorem encloses {q : Instance} {s : Word q.1.length}
    (hit : s ∈ choices q.1.length (MixedMatching.exceptional q)) (i : Fin q.1.length) :
    (ofList q.1.length (lower q) i = true → (s+ofList q.1.length q.1) i = true) ∧
    ((s+ofList q.1.length q.1) i = true → ofList q.1.length (upper q) i = true) := by
  constructor
  · intro bound
    cases read : (s+ofList q.1.length q.1) i with
    | true => rfl
    | false =>
      have no := (parityAt_exact q i false).mpr ⟨s,hit,read⟩
      change (parityAt q i.val).1 = true at no
      rw [lower_read,no] at bound
      contradiction
  · intro yes
    exact (upper_read q i).trans ((parityAt_exact q i true).mpr ⟨s,hit,yes⟩)

theorem upper_exact (q : Instance) (i : Fin q.1.length) :
    ofList q.1.length (upper q) i = true ↔
      ∃ s ∈ choices q.1.length (MixedMatching.exceptional q), (s+ofList q.1.length q.1) i = true := by
  rw [upper_read]
  exact parityAt_exact q i true

theorem lower_exact (q : Instance) (i : Fin q.1.length) :
    ofList q.1.length (lower q) i = true ↔
      ∀ s ∈ choices q.1.length (MixedMatching.exceptional q), (s+ofList q.1.length q.1) i = true := by
  rw [lower_read, Bool.not_eq_true',Bool.eq_false_iff]
  change (¬ permits (parityAt q i.val) false = true) ↔ _
  rw [parityAt_exact]
  simp only [not_exists,Bool.not_eq_false,not_and]

end BooleanWitnessAlgebra.Conditional.Syndrome.DemandEnvelope
