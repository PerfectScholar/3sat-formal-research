import ResidualNonGrowingPivotPairModes

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces

open Cslib.Logic.PL Cslib.Complexity
open TwoShared (arm)

set_option maxHeartbeats 1450000

def region (b : Bank) (linear : XORSAT.System) (e : Edge) : Bank :=
  b.filter fun q => noSplit linear e.1 q.1

def regions (b : Bank) : List Bank :=
  let linear := relaxed b
  (b.map (region b linear)).dedup

theorem mem_regions {b : Bank} {g : Bank} : g ∈ regions b ↔ ∃ e ∈ b, region b (relaxed b) e = g := by
  simp only [regions,List.mem_dedup,List.mem_map]

theorem regions_sub {b : Bank} {g : Bank} (hg : g ∈ regions b) : g ⊆ b := by
  obtain ⟨e,_,rfl⟩ := mem_regions.mp hg
  exact fun _ used => (List.mem_filter.mp used).1

theorem region_has_seed {b : Bank} {e : Edge} (h : e ∈ b) : e ∈ region b (relaxed b) e :=
  List.mem_filter.mpr ⟨h,(noSplit_exact ..).mpr (fun _ _ => rfl)⟩

theorem region_covers {b : Bank} {e : Edge} (h : e ∈ b) :
    ∃ g ∈ regions b, e ∈ g :=
  ⟨region b (relaxed b) e,mem_regions.mpr ⟨e,h,rfl⟩,region_has_seed h⟩

def Phase (g : Bank) (a : Nat → Bool) : Prop :=
  (encode g).eval a = true ∧ ∃ b : Bool, ∀ e ∈ g, mode a e.1 = b

theorem region_phase {b g : Bank} (hg : g ∈ regions b) {a : Nat → Bool}
    (model : (encode b).eval a = true) : Phase g a := by
  have original := (encode_exact b a).mp model
  have valid := model_relaxed model
  obtain ⟨e,_,rfl⟩ := mem_regions.mp hg
  refine ⟨(encode_exact _ _).mpr ?_,mode a e.1,?_⟩
  · exact fun q hq => original q (List.mem_filter.mp hq).1
  · intro q hq
    exact ((noSplit_exact ..).mp (List.mem_filter.mp hq).2 a valid).symm

private theorem toggle_eval (a : Nat → Bool) (l : Lit) :
    l.eval (fun v => !a v) = !l.eval a := by
  obtain ⟨v,b⟩ := l
  cases b <;> cases h : a v <;> simp [Literal.eval,h]

theorem toggle_phase {g : Bank} {a : Nat → Bool} (model : Phase g a) :
    Phase g (fun v => !a v) := by
  have sameMode (p : TwoShared.Pair) : mode (fun v => !a v) p = mode a p := by
    simp only [mode,toggle_eval]
    cases p.1.eval a <;> cases p.2.eval a <;> decide
  obtain ⟨sat,b,bit⟩ := model
  refine ⟨(encode_exact _ _).mpr ?_,b,?_⟩
  · intro e he
    obtain ⟨identical,rest⟩ := (exact_arm ..).mp ((encode_exact _ _).mp sat e he)
    apply (exact_arm ..).mpr
    simp only [sameMode,toggle_eval]
    exact ⟨identical,rest.imp id (fun neq h => neq (by simpa only [Bool.not_not] using congrArg Bool.not h))⟩
  · intro e he
    exact (sameMode e.1).trans (bit e he)

theorem uniform_phase (g : Bank) : uniform g = true ↔ ∃ a : Nat → Bool,Phase g a := by
  unfold uniform
  rw [Bool.or_eq_true_iff]
  constructor
  · rintro (yes | yes)
    · obtain ⟨a,h⟩ := (XORSAT.solve_eq_true_iff _).mp yes
      have ⟨mod,bit⟩ := (fiber_exact _ _ _).mp h
      exact ⟨a,mod,true,bit⟩
    · obtain ⟨a,h⟩ := (XORSAT.solve_eq_true_iff _).mp yes
      have ⟨mod,bit⟩ := (fiber_exact _ _ _).mp h
      exact ⟨a,mod,false,bit⟩
  · rintro ⟨a,mod,b,bit⟩
    cases b
    · exact .inr ((XORSAT.solve_eq_true_iff _).mpr ⟨a,(fiber_exact ..).mpr ⟨mod,bit⟩⟩)
    · exact .inl ((XORSAT.solve_eq_true_iff _).mpr ⟨a,(fiber_exact ..).mpr ⟨mod,bit⟩⟩)

def difference (x y : Nat) (b : Bool) : AffineEquation Nat := ⟨[x,y],b⟩

private theorem holds_difference (x y : Nat) (b : Bool) (a : Nat → Bool) :
    (difference x y b).Holds a ↔ a x + a y = b := by
  simp [difference,AffineEquation.Holds]

def trial (g : Bank) (p : Nat × Nat) (d : Bool) : Bool :=
  let pin := difference p.1 p.2 d
  XORSAT.solve (pin :: fiber true g) || XORSAT.solve (pin :: fiber false g)

theorem trial_exact (g : Bank) (p : Nat × Nat) (d : Bool) :
    trial g p d = true ↔ ∃ a : Nat → Bool, Phase g a ∧ a p.1 + a p.2 = d := by
  have exactCase (b : Bool) :
      XORSAT.solve (difference p.1 p.2 d :: fiber b g) = true ↔
        ∃ a : Nat → Bool, (encode g).eval a = true ∧ (∀ e ∈ g, mode a e.1 = b) ∧
          a p.1 + a p.2 = d := by
    rw [XORSAT.solve_eq_true_iff]
    unfold XORSAT.Satisfiable
    apply exists_congr
    intro a
    have inside : AffineSystem.Holds (difference p.1 p.2 d :: fiber b g) a ↔
        (difference p.1 p.2 d).Holds a ∧ (fiber b g).Holds a := by
      simp [AffineSystem.Holds]
    rw [inside,holds_difference,fiber_exact]
    tauto
  unfold trial
  rw [Bool.or_eq_true_iff,exactCase true,exactCase false]
  constructor
  · rintro (⟨a,mod,bit,h⟩ | ⟨a,mod,bit,h⟩)
    · exact ⟨a,⟨mod,true,bit⟩,h⟩
    · exact ⟨a,⟨mod,false,bit⟩,h⟩
  · rintro ⟨a,⟨mod,b,bit⟩,h⟩
    cases b
    · exact .inr ⟨a,mod,bit,h⟩
    · exact .inl ⟨a,mod,bit,h⟩

def impossible : XORSAT.System := [⟨[],true⟩]

private theorem impossible_holds (a : Nat → Bool) : ¬ impossible.Holds a := by
  simp [impossible,AffineSystem.Holds,AffineEquation.Holds]

def pairSummary (g : Bank) (p : Nat × Nat) : XORSAT.System :=
  let low := trial g p false
  let high := trial g p true
  if low then
    if high then [] else [difference p.1 p.2 false]
  else
    if high then [difference p.1 p.2 true] else impossible

theorem pairSummary_exact (g : Bank) (p : Nat × Nat) (a : Nat → Bool) :
    (pairSummary g p).Holds a ↔ trial g p (a p.1 + a p.2) = true := by
  cases bit : a p.1 + a p.2 <;>
    cases lo : trial g p false <;> cases hi : trial g p true <;>
    simp [pairSummary,lo,hi,bit,impossible,AffineSystem.Holds,AffineEquation.Holds,difference]

private theorem same_second {a c : Nat → Bool} {x y : Nat}
    (first : c x = a x) (both : c x + c y = a x + a y) : c y = a y := by
  rw [first] at both
  exact add_left_cancel both

private theorem flip_first {a c : Nat → Bool} {x : Nat} (different : c x ≠ a x) :
    (!c x) = a x := by
  cases hx : c x <;> cases hy : a x <;> simp_all

private theorem flip_add (x y : Bool) : (!x) + (!y) = x + y := by cases x <;> cases y <;> decide

theorem pair_extension (g : Bank) (x y : Nat) (a : Nat → Bool) :
    (pairSummary g (x,y)).Holds a ↔
      ∃ w : Nat → Bool, Phase g w ∧ (∀ v ∈ [x,y], w v = a v) := by
  rw [pairSummary_exact,trial_exact]
  constructor
  · rintro ⟨c,mod,h⟩
    by_cases first : c x = a x
    · exact ⟨c,mod,by simpa [first] using same_second first h⟩
    · let w (v : Nat) := !c v
      have left : w x = a x := flip_first first
      have sumEq : w x + w y = a x + a y := (flip_add (c x) (c y)).trans h
      exact ⟨w,toggle_phase mod,by simpa [left] using same_second left sumEq⟩
  · rintro ⟨c,mod,agrees⟩
    exact ⟨c,mod,by rw [agrees x (by simp),agrees y (by simp)]⟩

def summarize (g : Bank) (ports : List Nat) : XORSAT.System :=
  let p := (ports.headD 0,ports.tail.headD 0)
  if 2 ≤ ports.length then pairSummary g p else if uniform g then [] else impossible

theorem summary_extension (g : Bank) (ports : List Nat) (fit : ports.length ≤ 2) (a : Nat → Bool) :
    (summarize g ports).Holds a ↔ ∃ w : Nat → Bool, Phase g w ∧ (∀ v ∈ ports,w v = a v) := by
  cases ports with
  | nil =>
    by_cases sat : uniform g = true
    · simpa [summarize,sat,AffineSystem.Holds] using (uniform_phase g).mp sat
    · have none : ¬ ∃ w : Nat → Bool, Phase g w := fun yes => sat ((uniform_phase g).mpr yes)
      simp [summarize,sat,impossible_holds,none]
  | cons x tail =>
    cases tail with
    | nil =>
      by_cases sat : uniform g = true
      · have lifted : ∃ w : Nat → Bool, Phase g w ∧ w x = a x := by
          obtain ⟨w,mod⟩ := (uniform_phase g).mp sat
          by_cases eq : w x = a x
          · exact ⟨w,mod,eq⟩
          · exact ⟨fun v => !w v,toggle_phase mod,flip_first eq⟩
        simpa [summarize,sat,AffineSystem.Holds] using lifted
      · have none : ¬ ∃ w : Nat → Bool, Phase g w ∧ w x = a x :=
          fun ⟨w,mod,_⟩ => sat ((uniform_phase g).mpr ⟨w,mod⟩)
        simp [summarize,sat,impossible_holds,none]
    | cons y rest =>
      have restEmpty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at fit; omega)
      subst rest
      simpa [summarize] using pair_extension g x y a

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces
