import ResidualColourPairBankModels

/-! Separate membership in the hub colour from the remaining two colours. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice

open Cslib.Logic.PL
open Erase (Pattern inspect erase)
open PairBoundary (Hue allows)
open ColourDomain.HallPeel (mem_neighbourhood)

def row (bit : Bool) (e : Edge) : Clause Nat := [(e.1,bit),(e.2,bit)]

def active (p : Pattern) : List Edge :=
  (table p).filter fun e => adjacent (erase p) e.1 e.2

def frame (p : Pattern) : CNF Nat := ((erase p).2.map (row false)) ++ ((active p).map (row true))

def membership (f : Nat → Hue) (h : Hue) (v : Nat) : Bool := decide (f v = h)

def remainingBit (h a : Hue) : Bool := decide (a = if h = 0 then 1 else 0)

def paint (chosen tint : Nat → Bool) (v : Nat) : Hue :=
  if chosen v then 0 else if tint v then 1 else 2

def ResidualSigns (p : Pattern) (chosen tint : Nat → Bool) : Prop :=
  (∀ e ∈ (erase p).2, chosen e.1 = false → chosen e.2 = false → tint e.1 ≠ tint e.2) ∧
  (∀ e ∈ table p, chosen e.1 = false → chosen e.2 = false → tint e.1 = tint e.2)

theorem row_exact (bit : Bool) (e : Edge) (z : Nat → Bool) :
    (row bit e).eval z = true ↔ z e.1 = bit ∨ z e.2 = bit := by
  simp [row]

theorem frame_width (p : Pattern) : ∀ r ∈ frame p, r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with neg | pos
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp neg
    exact Nat.le_refl 2
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp pos
    exact Nat.le_refl 2

theorem frame_exact (p : Pattern) (z : Nat → Bool) :
    (frame p).eval z = true ↔
      (∀ e ∈ (erase p).2, z e.1 = false ∨ z e.2 = false) ∧
      (∀ e ∈ active p, z e.1 = true ∨ z e.2 = true) := by
  constructor
  · intro sat
    have all := (CNF.eval_eq_true_iff ..).mp sat
    exact ⟨fun e he => (row_exact _ _ _).mp (all _ (List.mem_append.mpr (.inl (List.mem_map_of_mem he)))),
      fun e he => (row_exact _ _ _).mp (all _ (List.mem_append.mpr (.inr (List.mem_map_of_mem he))))⟩
  · rintro ⟨neg,pos⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c used
    rcases List.mem_append.mp used with below | above
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp below
      exact (row_exact _ _ _).mpr (neg e he)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp above
      exact (row_exact _ _ _).mpr (pos e he)

theorem exterior_edge_names {p : Pattern} {e : Edge} (used : e ∈ (erase p).2) :
    e.1 ∈ (erase p).1 ∧ e.2 ∈ (erase p).1 := by
  have check := (List.mem_filter.mp used).2
  exact (Bool.and_eq_true_iff.mp check).imp List.contains_iff_mem.mp List.contains_iff_mem.mp

private theorem outside_mem {p : Pattern} {c v : Nat} (used : v ∈ Erase.outsideNeighbours p c) :
    v ∈ (erase p).1 := by
  obtain ⟨near,keep⟩ := List.mem_filter.mp used
  exact Erase.erase_mem.mpr ⟨(mem_neighbourhood.mp near).1,keep⟩

theorem table_names {p : Pattern} {e : Edge} (used : e ∈ table p) :
    e.1 ∈ (erase p).1 ∧ e.2 ∈ (erase p).1 := by
  obtain ⟨c,_,a,b,found,rfl⟩ := table_mem.mp used
  have ha : a ∈ (erase p).1 := outside_mem (found ▸ List.mem_cons_self)
  have hb : b ∈ (erase p).1 := outside_mem (found ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  unfold canon
  split
  · exact ⟨ha,hb⟩
  · exact ⟨hb,ha⟩

theorem model_frame {p : Pattern} {f : Nat → Hue} {h : Hue} (proper : Proper (erase p) f)
    (works : ∀ e ∈ table p,allows f e h) : (frame p).eval (membership f h) = true := by
  apply (frame_exact p _).mpr
  constructor
  · intro e used
    obtain ⟨left,right⟩ := exterior_edge_names used
    have different := proper _ left _ right (adjacent_iff.mpr (.inl used))
    simpa only [membership,decide_eq_false_iff_not,not_and_or] using
      (show ¬ (f e.1 = h ∧ f e.2 = h) from fun both => different (both.1.trans both.2.symm))
  · intro e used
    obtain ⟨stored,edge⟩ := List.mem_filter.mp used
    obtain ⟨left,right⟩ := table_names stored
    have different := proper _ left _ right edge
    rcases works e stored with same | chooseLeft | chooseRight
    · exact (different same).elim
    · exact .inl (decide_eq_true chooseLeft.symm)
    · exact .inr (decide_eq_true chooseRight.symm)

private theorem remaining_bit_exact (h a b : Hue) (ha : a ≠ h) (hb : b ≠ h) :
    remainingBit h a = remainingBit h b ↔ a = b := by
  revert h a b
  decide +kernel

private theorem model_signs {p : Pattern} {f : Nat → Hue} {h : Hue} (proper : Proper (erase p) f)
    (works : ∀ e ∈ table p,allows f e h) : ResidualSigns p (membership f h) (remainingBit h ∘ f) := by
  constructor
  · intro e used ha hb
    obtain ⟨left,right⟩ := exterior_edge_names used
    have different := proper _ left _ right (adjacent_iff.mpr (.inl used))
    exact fun same => different ((remaining_bit_exact h _ _ (of_decide_eq_false ha) (of_decide_eq_false hb)).mp same)
  · intro e used ha hb
    rcases works e used with same | chosen | chosen
    · exact congrArg (remainingBit h) same
    · exact (of_decide_eq_false ha chosen.symm).elim
    · exact (of_decide_eq_false hb chosen.symm).elim

private theorem palette_edge (a b x y : Bool) (notBoth : a = false ∨ b = false)
    (proper : a = false → b = false → x ≠ y) :
    (if a then (0 : Hue) else if x then 1 else 2) ≠ (if b then 0 else if y then 1 else 2) := by
  revert a b x y
  decide +kernel

private theorem palette_pair (a b x y : Bool) (proper : a = false → b = false → x = y) :
    (if a then (0 : Hue) else if x then 1 else 2) = (if b then 0 else if y then 1 else 2) ∨
      a = true ∨ b = true := by
  revert a b x y
  decide +kernel

theorem paint_proper {p : Pattern} {z d : Nat → Bool} (sat : (frame p).eval z = true)
    (signs : ResidualSigns p z d) : Proper (erase p) (paint z d) := by
  have edgeNe (e : Edge) (used : e ∈ (erase p).2) : paint z d e.1 ≠ paint z d e.2 :=
    palette_edge _ _ _ _ (((frame_exact p z).mp sat).1 e used) (signs.1 e used)
  intro a _ b _ link
  rcases adjacent_iff.mp link with forward | backward
  · exact edgeNe (a,b) forward
  · exact (edgeNe (b,a) backward).symm

theorem paint_supports {p : Pattern} {z d : Nat → Bool} (signs : ResidualSigns p z d) :
    ∀ e ∈ table p,allows (paint z d) e 0 := by
  intro e used
  rcases palette_pair (z e.1) (z e.2) (d e.1) (d e.2) (signs.2 e used) with same | left | right
  · exact .inl same
  · exact .inr (.inl (by simp [paint,left]))
  · exact .inr (.inr (by simp [paint,right]))

theorem boundary_exact {g : Graph} {seed : Nat} (live : seed ∈ g.1) (good : shape (inspect (g,seed)) = true) :
    Colourable g 3 ↔ ∃ z d : Nat → Bool, (frame (inspect (g,seed))).eval z = true ∧
      ResidualSigns (inspect (g,seed)) z d := by
  constructor
  · rintro ⟨f,fit⟩
    obtain ⟨proper,h,works⟩ := (models_exact live good f).mp ⟨f,fit,fun _ _ => rfl⟩
    exact ⟨membership f h,remainingBit h ∘ f,model_frame proper works,model_signs proper works⟩
  · rintro ⟨z,d,fit,signed⟩
    obtain ⟨after,proper,_⟩ := (models_exact live good (paint z d)).mpr
      ⟨paint_proper fit signed,0,paint_supports signed⟩
    exact ⟨after,proper⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice
