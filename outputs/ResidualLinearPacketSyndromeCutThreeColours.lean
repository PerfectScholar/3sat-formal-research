import ResidualLinearPacketSyndromeCutKernelCore

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.ThreeColours

abbrev Colour := Bool × Bool × Bool

def zero : Colour := (false,false,false)
def first : Colour := (true,false,false)
def second : Colour := (false,true,false)
def third : Colour := (false,false,true)

def difference (x y : Colour) : Colour :=
  (x.1 ^^ y.1,x.2.1 ^^ y.2.1,x.2.2 ^^ y.2.2)

private theorem bit_twice (x y : Bool) : (x ^^ (x ^^ y)) = y := by cases x <;> cases y <;> rfl

private theorem bit_translate (a b k : Bool) : ((a ^^ k) ^^ (b ^^ k)) = (a ^^ b) := by
  cases a <;> cases b <;> cases k <;> rfl

theorem difference_self (x : Colour) : difference x x = zero := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem difference_right_zero (x : Colour) : difference x zero = x := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem translation_preserves (a b k : Colour) :
    difference (difference a k) (difference b k) = difference a b :=
  Prod.ext (bit_translate ..) (Prod.ext (bit_translate ..) (bit_translate ..))

theorem right_eq_of_difference {x y d : Colour} (h : difference x y = d) :
    y = difference x d := by
  subst d
  exact (Prod.ext (bit_twice ..) (Prod.ext (bit_twice ..) (bit_twice ..))).symm

private def merge (repr : Colour → Colour) (a b x : Colour) : Colour :=
  if repr x = repr b then repr a else repr x

private theorem merge_respects {repr : Colour → Colour} (a b : Colour) {x y : Colour}
    (same : repr x = repr y) : merge repr a b x = merge repr a b y := by
  simp only [merge,same]

private theorem merge_ends (repr : Colour → Colour) (a b : Colour) :
    merge repr a b a = merge repr a b b := by
  by_cases eq : repr a = repr b <;> simp [merge,eq]

def components (a b : Colour) : Colour → Colour :=
  let afterFirst := merge id zero first
  let afterSecond := merge afterFirst a (difference a second)
  merge afterSecond b (difference b third)

theorem first_joined (a b : Colour) : components a b zero = components a b first :=
  merge_respects _ _ (merge_respects _ _ (merge_ends id zero first))

theorem second_joined (a b : Colour) : components a b a = components a b (difference a second) :=
  merge_respects _ _ (merge_ends (merge id zero first) a (difference a second))

theorem third_joined (a b : Colour) : components a b b = components a b (difference b third) :=
  merge_ends _ b (difference b third)

private def colours : List Colour :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

private theorem colour_mem (x : Colour) : x ∈ colours := by
  rcases x with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

def hasMissing (a b : Colour) : Bool :=
  colours.any fun d => (d != zero) && colours.all fun x => colours.all fun y =>
    (components a b x != components a b y) || (difference x y != d)

/-! With the first edge placed at the origin, only 64 arrangements of the other two remain. -/
theorem no_seven (a b : Colour) :
    ∃ d : Colour, d ≠ zero ∧ ∀ x y, components a b x = components a b y → difference x y ≠ d := by
  have checked : colours.all (fun x => colours.all (hasMissing x)) = true := by decide +kernel
  have yes := List.all_eq_true.mp (List.all_eq_true.mp checked a (colour_mem a)) b (colour_mem b)
  obtain ⟨d,_,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨nonzero,checks⟩ := Bool.and_eq_true_iff.mp hit
  refine ⟨d,bne_iff_ne.mp nonzero,?_⟩
  intro x y connected
  have here := List.all_eq_true.mp (List.all_eq_true.mp checks x (colour_mem x)) y (colour_mem y)
  rw [connected] at here
  exact bne_iff_ne.mp (by simpa only [bne_self_eq_false,Bool.false_or] using here)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.ThreeColours
