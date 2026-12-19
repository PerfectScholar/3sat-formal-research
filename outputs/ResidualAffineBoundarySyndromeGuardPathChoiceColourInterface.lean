import ResidualAffineBoundarySyndromeGuardPathChoiceColourHardness

/-! Exact boundary relations for a pair of three-colour sites. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Graph ShortCycleFree adjacent adjacent_symm)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

abbrev Pin := Nat × Color
abbrev Mask := Bool × Bool × Bool

def hits (g : Graph) (u : Nat) (c : Color) (p : Pin) : Bool :=
  adjacent g u p.1 && p.2 == c

def openAt (g : Graph) (p : List Pin) (u : Nat) (c : Color) : Bool :=
  !(p.any (hits g u c))

def mask (g : Graph) (p : List Pin) (u : Nat) : Mask :=
  (openAt g p u 0,openAt g p u 1,openAt g p u 2)

def has (m : Mask) (c : Color) : Bool :=
  if c = 0 then m.1 else if c = 1 then m.2.1 else m.2.2

def someColour (m : Mask) : Bool := m.1 || m.2.1 || m.2.2

def only (m : Mask) (c : Color) : Bool :=
  has m c && (List.finRange 3).all (fun d => d == c || !has m d)

def pairTest (edge : Bool) (l r : Mask) : Bool :=
  someColour l && someColour r &&
    !(edge && (List.finRange 3).any (fun c => only l c && only r c))

def extendible (g : Graph) (u v : Nat) (p : List Pin) : Prop :=
  ∃ c d : Color,openAt g p u c = true ∧ openAt g p v d = true ∧
    (adjacent g u v = false ∨ c ≠ d)

theorem has_mask (g : Graph) (p : List Pin) (u : Nat) (c : Color) :
    has (mask g p u) c = openAt g p u c := by
  fin_cases c <;> rfl

theorem open_iff {g : Graph} {p : List Pin} {u : Nat} {c : Color} :
    openAt g p u c = true ↔ ∀ q ∈ p,adjacent g u q.1 = false ∨ q.2 ≠ c := by
  simp only [openAt,hits,Bool.not_eq_true',List.any_eq_false,Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro no q hq
    cases h : adjacent g u q.1
    · exact Or.inl rfl
    · exact Or.inr (fun eq => no q hq ⟨h,eq⟩)
  · intro fits q hq ⟨near,eq⟩
    exact (fits q hq).elim (fun away => Bool.noConfusion (away.symm.trans near)) (· eq)

theorem blocked_iff {g : Graph} {p : List Pin} {u : Nat} {c : Color} :
    openAt g p u c = false ↔ ∃ q ∈ p,adjacent g u q.1 = true ∧ q.2 = c := by
  simp [openAt,hits,List.any_eq_true,Bool.and_eq_true]

private theorem someColour_spec (m : Mask) :
    someColour m = true ↔ ∃ c : Color,has m c = true := by
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with h | h
    · rcases Bool.or_eq_true_iff.mp h with h | h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨c,h⟩
    fin_cases c <;> simp_all [someColour,has]

private theorem only_spec (m : Mask) (c : Color) :
    only m c = true ↔ has m c = true ∧ ∀ d : Color,has m d = true → d = c := by
  simp only [only,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,true_implies,
    Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨fun ⟨yes,one⟩ => ⟨yes,fun d live => (one d).resolve_right (fun no => no live)⟩,
    fun ⟨yes,one⟩ => ⟨yes,fun d => by
      by_cases live : has m d = true
      · exact Or.inl (one d live)
      · exact Or.inr live⟩⟩

theorem no_extension_iff {g : Graph} {u v : Nat} {p : List Pin} :
    ¬ extendible g u v p ↔
      (∀ c : Color,openAt g p u c = false) ∨ (∀ c : Color,openAt g p v c = false) ∨
        (adjacent g u v = true ∧ ∃ c : Color,
          ∀ d : Color,d ≠ c → openAt g p u d = false ∧ openAt g p v d = false) := by
  classical
  constructor
  · intro no
    by_cases l : ∃ c,openAt g p u c = true
    · by_cases r : ∃ d,openAt g p v d = true
      · obtain ⟨c,hc⟩ := l
        obtain ⟨d,hd⟩ := r
        have edge : adjacent g u v = true := by
          cases h : adjacent g u v
          · exact False.elim (no ⟨c,d,hc,hd,Or.inl h⟩)
          · rfl
        have eq : c = d := Classical.byContradiction (fun ne => no ⟨c,d,hc,hd,Or.inr ne⟩)
        subst d
        exact Or.inr (Or.inr ⟨edge,c,fun e ne =>
          ⟨Bool.eq_false_iff.mpr (fun live => no ⟨e,c,live,hd,Or.inr ne⟩),
            Bool.eq_false_iff.mpr (fun live => no ⟨c,e,hc,live,Or.inr ne.symm⟩)⟩⟩)
      · exact Or.inr (Or.inl (fun d => Bool.eq_false_iff.mpr (fun hd => r ⟨d,hd⟩)))
    · exact Or.inl (fun c => Bool.eq_false_iff.mpr (fun hc => l ⟨c,hc⟩))
  · rintro (l | r | ⟨edge,e,both⟩) ⟨c,d,hc,hd,link⟩
    · exact Bool.noConfusion ((l c).symm.trans hc)
    · exact Bool.noConfusion ((r d).symm.trans hd)
    · have ce : c = e := Classical.byContradiction (fun ne => Bool.noConfusion ((both c ne).1.symm.trans hc))
      have de : d = e := Classical.byContradiction (fun ne => Bool.noConfusion ((both d ne).2.symm.trans hd))
      exact link.elim (fun away => Bool.noConfusion (away.symm.trans edge))
        (fun ne => ne (ce.trans de.symm))

theorem pairTest_exact (g : Graph) (u v : Nat) (p : List Pin) :
    pairTest (adjacent g u v) (mask g p u) (mask g p v) = true ↔ extendible g u v p := by
  let clash := adjacent g u v && (List.finRange 3).any
    (fun c => only (mask g p u) c && only (mask g p v) c)
  have complement : (!clash) = true ↔ ¬ clash = true := by cases clash <;> decide
  have clash_exact : clash = true ↔ adjacent g u v = true ∧ ∃ c : Color,
      (openAt g p u c = true ∧ ∀ d : Color,openAt g p u d = true → d = c) ∧
      (openAt g p v c = true ∧ ∀ d : Color,openAt g p v d = true → d = c) := by
    simp only [clash,Bool.and_eq_true,List.any_eq_true,List.mem_finRange,true_and,only_spec,has_mask]
  change (someColour (mask g p u) && someColour (mask g p v) && !clash) = true ↔ _
  simp only [Bool.and_eq_true,someColour_spec,has_mask,complement,clash_exact]
  constructor
  · rintro ⟨⟨left,right⟩,coexists⟩
    by_contra no
    rcases no_extension_iff.mp no with bad | bad | ⟨edge,c,bad⟩
    · obtain ⟨a,ha⟩ := left
      exact Bool.noConfusion ((bad a).symm.trans ha)
    · obtain ⟨b,hb⟩ := right
      exact Bool.noConfusion ((bad b).symm.trans hb)
    · have unique (d : Color) : (openAt g p u d = true → d = c) ∧ (openAt g p v d = true → d = c) := by
        constructor
        · exact fun h => Classical.byContradiction (fun ne => Bool.noConfusion ((bad d ne).1.symm.trans h))
        · exact fun h => Classical.byContradiction (fun ne => Bool.noConfusion ((bad d ne).2.symm.trans h))
      obtain ⟨a,ha⟩ := left
      obtain ⟨b,hb⟩ := right
      exact coexists ⟨edge,c,⟨(unique a).1 ha ▸ ha,fun d => (unique d).1⟩,
        ⟨(unique b).2 hb ▸ hb,fun d => (unique d).2⟩⟩
  · rintro ⟨a,b,ha,hb,compatible⟩
    refine ⟨⟨⟨a,ha⟩,⟨b,hb⟩⟩,?_⟩
    rintro ⟨edge,c,⟨_,left⟩,⟨_,right⟩⟩
    exact compatible.elim (fun away => Bool.noConfusion (away.symm.trans edge))
      (fun ne => ne ((left a ha).trans (right b hb).symm))

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface
