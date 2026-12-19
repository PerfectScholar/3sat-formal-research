import ResidualNAEQuadraticCliqueFiveMass

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary

open Iteration (evalInteger)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (lookup expand)
open TripleBoundary (pairOptions pair_read)
open scoped BigOperators

set_option maxHeartbeats 3500000

abbrev Names := FourBoundary.Ports × Nat
abbrev State := Bool × FourBoundary.State
abbrev Profile := FourBoundary.Profile × FourBoundary.Profile

def names (p : Names) : Ports :=
  ![p.1.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2,p.2]

def portNames (p : Names) : List Nat := List.ofFn (names p)

def Ordered (p : Names) : Prop := FourBoundary.Ordered p.1 ∧ p.1.2.2.2 < p.2

theorem names_injective {p : Names} (ordered : Ordered p) : Function.Injective (names p) := by
  rcases ordered with ⟨⟨ab,bc,cd⟩,de⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (change _ = _ at h; dsimp [names] at h; omega)

def relativePins (b : Pins) : State :=
  (b 0 == b 4,b 0 == b 1,b 0 == b 2,b 0 == b 3)

def relative (p : Names) (a : Nat → Bool) : State :=
  (a p.1.1 == a p.2,FourBoundary.agreement p.1 a)

theorem relative_eq (p : Names) (a : Nat → Bool) : relative p a = relativePins (fun i => a (names p i)) := rfl

def read (m : Profile) (s : State) : Int :=
  FourBoundary.read (if s.1 then m.2 else m.1) s.2

def fromFace (f : FourBoundary.State → Int) : FourBoundary.Profile :=
  ((f (false,false,false),f (false,false,true),f (false,true,false),f (false,true,true)),
    (f (true,false,false),f (true,false,true),f (true,true,false),f (true,true,true)))

theorem read_fromFace (f : FourBoundary.State → Int) (s : FourBoundary.State) :
    FourBoundary.read (fromFace f) s = f s := by
  rcases s with ⟨_ | _,_ | _,_ | _⟩ <;> rfl

def shift (m : FourBoundary.Profile) (c : Int) : FourBoundary.Profile :=
  fromFace (fun s => FourBoundary.read m s + c)

def states : List State :=
  (masks.map (false,·)) ++ (masks.map (true,·))

theorem all_states (s : State) : s ∈ states := by
  rcases s with ⟨_ | _,_ | _,_ | _,_ | _⟩ <;> decide

def identification (p : Names) (b : Bool) : List (Nat × Nat × Bool) :=
  [(p.2,(p.1.1,!b))]

def condition (p : Names) (b : Bool) (xs : List Coupling) : Energy :=
  Budget.transport (identification p b) (0,xs)

def readSlice (clauses : Nat) (p : Names) (b : Bool) (xs : List Coupling) : Option FourBoundary.Profile :=
  let c := condition p b xs
  (FourBoundary.profile clauses p.1 c.2).map (fun m => shift m (-c.1))

def profile (clauses : Nat) (p : Names) (xs : List Coupling) : Option Profile :=
  pairOptions (readSlice clauses p false xs) (readSlice clauses p true xs)

private theorem expand_other {p : Names} {b : Bool} (a : Nat → Bool) {v : Nat} (h : v ≠ p.2) :
    expand (identification p b) a v = a v := by
  simp [expand,identification,lookup,Ne.symm h]

private theorem expand_last (p : Names) (b : Bool) (a : Nat → Bool) :
    expand (identification p b) a p.2 = (a p.1.1 ^^ !b) := by
  simp [expand,identification,lookup]

private theorem expand_relative {p : Names} (h : Ordered p) (b : Bool) (a : Nat → Bool) :
    relative p (expand (identification p b) a) = (b,FourBoundary.agreement p.1 a) := by
  rcases h with ⟨⟨h₀,h₁,h₂⟩,h₃⟩
  have n₀ := ne_of_lt (h₀.trans (h₁.trans (h₂.trans h₃)))
  have n₁ := ne_of_lt (h₁.trans (h₂.trans h₃))
  have n₂ := ne_of_lt (h₂.trans h₃)
  have n₃ := ne_of_lt h₃
  simp only [relative,FourBoundary.agreement,expand_other a n₀,expand_other a n₁,expand_other a n₂,
    expand_other a n₃,expand_last]
  cases a p.1.1 <;> cases b <;> rfl

private theorem expand_fixed {p : Names} {b : Bool} {a : Nat → Bool}
    (h : (relative p a).1 = b) : expand (identification p b) a = a := by
  have bit (x y : Bool) : (x ^^ !(x == y)) = y := by cases x <;> cases y <;> rfl
  funext v
  by_cases eq : v = p.2
  · subst v
    rw [expand_last,← h]
    exact bit (a p.1.1) (a p.2)
  · exact expand_other a eq

private def RelativeMinimum (p : Names) (s : State) (xs : List Coupling) (v : Int) : Prop :=
  (∃ a : Nat → Bool, relative p a = s ∧ evalInteger xs a = v) ∧
    ∀ a : Nat → Bool, relative p a = s → v ≤ evalInteger xs a

private theorem slice_exact {clauses : Nat} {p : Names} (ordered : Ordered p) {b : Bool}
    {xs : List Coupling} {m : FourBoundary.Profile} (h : readSlice clauses p b xs = some m)
    (s : FourBoundary.State) : RelativeMinimum p (b,s) xs (FourBoundary.read m s) := by
  let c := condition p b xs
  change (FourBoundary.profile clauses p.1 c.2).map (fun t => shift t (-c.1)) = some m at h
  cases eq : FourBoundary.profile clauses p.1 c.2 with
  | none => simp [eq] at h
  | some t =>
    have hm : shift t (-c.1) = m := by simpa [eq] using h
    rw [← hm,shift,read_fromFace]
    obtain ⟨⟨a,ha,score⟩,lower⟩ := FourBoundary.profile_exact ordered.1 eq s
    have move (z : Nat → Bool) : evalInteger xs (expand (identification p b) z) = evalInteger c.2 z - c.1 :=
      PairBoundary.transported_value (identification p b) xs z
    refine ⟨⟨expand (identification p b) a,by simp only [expand_relative ordered,ha],?_⟩,?_⟩
    · rw [move,score,sub_eq_add_neg]
    · intro z hz
      have keep := move z
      rw [expand_fixed (congrArg Prod.fst hz)] at keep
      have known := lower z (congrArg Prod.snd hz)
      omega

theorem relative_profile_exact {clauses : Nat} {p : Names} (ordered : Ordered p)
    {xs : List Coupling} {m : Profile} (h : profile clauses p xs = some m) (s : State) :
    RelativeMinimum p s xs (read m s) := by
  obtain ⟨a,b⟩ := pair_read h
  rcases s with ⟨_ | _,r⟩
  · exact slice_exact ordered a r
  · exact slice_exact ordered b r

theorem shifted_model_value (b : Bool) (a : Nat → Bool) (xs : List Coupling) :
    evalInteger xs (fun v => a v ^^ b) = evalInteger xs a := by
  unfold evalInteger
  congr 1
  apply List.map_congr_left
  intro r _
  have bits (x y : Bool) : ((x ^^ b) == (y ^^ b)) = (x == y) := by
    cases b <;> cases x <;> cases y <;> rfl
  simp only [bits]

theorem absolute_of_relative {p : Names} {s : Pins} {xs : List Coupling} {v : Int}
    (h : RelativeMinimum p (relativePins s) xs v) : IsConditionalMinimum (names p) s xs v := by
  obtain ⟨⟨a,matchA,val⟩,lower⟩ := h
  let flip := a (names p 0) ^^ s 0
  have pinCheck (i : Port) : (a (names p 0) == a (names p i)) = (s 0 == s i) := by
    rw [relative_eq] at matchA
    fin_cases i
    · simp
    · exact congrArg (fun q => q.2.1) matchA
    · exact congrArg (fun q => q.2.2.1) matchA
    · exact congrArg (fun q => q.2.2.2) matchA
    · exact congrArg Prod.fst matchA
  have bit (x y u v : Bool) (h : (x == y) = (u == v)) : (y ^^ (x ^^ u)) = v := by
    cases x <;> cases y <;> cases u <;> cases v <;> simp_all
  refine ⟨⟨fun v => a v ^^ flip,fun i => bit _ _ _ _ (pinCheck i),?_⟩,?_⟩
  · rwa [shifted_model_value]
  · intro b hb
    apply lower b
    rw [relative_eq,funext hb]

theorem profile_exact {clauses : Nat} {p : Names} (ordered : Ordered p)
    {xs : List Coupling} {m : Profile} (h : profile clauses p xs = some m) (s : Pins) :
    IsConditionalMinimum (names p) s xs (read m (relativePins s)) :=
  absolute_of_relative (relative_profile_exact ordered h _)

theorem profile_parity {clauses : Nat} {p : Names} (ordered : Ordered p)
    {xs : List Coupling} {m : Profile} (h : profile clauses p xs = some m) (s t : State) :
    read m s % 2 = read m t % 2 := by
  obtain ⟨a,_,ha⟩ := (relative_profile_exact ordered h s).1
  obtain ⟨b,_,hb⟩ := (relative_profile_exact ordered h t).1
  rw [← ha,← hb]
  exact PairBoundary.Summary.eval_parity xs a b

def sumProfiles (ms : List Profile) : Profile :=
  (FourBoundary.sumProfiles (ms.map Prod.fst),FourBoundary.sumProfiles (ms.map Prod.snd))

theorem sum_read (ms : List Profile) (s : State) : read (sumProfiles ms) s = (ms.map (fun m => read m s)).sum := by
  rcases s with ⟨_ | _,r⟩ <;>
    simp only [sumProfiles,read,ite_true,Bool.false_eq_true,ite_false,FourBoundary.sum_read,List.map_map,Function.comp_def]

#print axioms relative_profile_exact
#print axioms profile_exact
#print axioms profile_parity

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary
