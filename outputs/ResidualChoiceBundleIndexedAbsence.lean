import ResidualChoiceBundleOrdinalCapacity

/-! A deletion justification names a prior row by index. One earlier absence
can justify several later deletions without replaying a search of the prefix. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.IndexedAbsence

open Interface (Cell)

abbrev Evidence := Bool × Option Nat

structure Rule where
  left : Nat
  right : Nat
  via : Cell
  witnesses : List Evidence

def decoded (catalog : Array Offer) (r : Rule) : Link :=
  (catalog.getD r.left ((0,none),[]),catalog.getD r.right ((0,none),[]))

def supportedBy (catalog : Array Offer) (rules : Array Rule) (i : Nat) (link : Link) :
    Option Nat → Bool
  | none => (link.1.1 == link.2.1) || !(Support.compatible link.1.2 link.2.2)
  | some j => decide (j < i) && (rules[j]?.any fun r => decoded catalog r == link)

def covered (check : Offer → Evidence → Bool) : List Offer → List Evidence → Bool
  | [],[] => true
  | a::as,e::es => check a e && covered check as es
  | _,_ => false

def validates (cells : Family) (catalog : Array Offer) (rules : Array Rule)
    (i : Nat) (r : Rule) : Bool :=
  let (a,b) := decoded catalog r
  cells.contains r.via && (r.via.1 != a.1) && (r.via.1 != b.1) &&
    covered (fun c e => supportedBy catalog rules i ((if e.1 then b else a),c) e.2)
      (offers r.via) r.witnesses

def verify (cells : Family) (catalog : Array Offer) (rules : Array Rule) : Bool :=
  (List.range rules.size).all (fun i => rules[i]?.any (validates cells catalog rules i))

private theorem covered_witness {check : Offer → Evidence → Bool} {xs : List Offer}
    {es : List Evidence} (valid : covered check xs es = true) :
    ∀ a ∈ xs, ∃ e, check a e = true := by
  induction xs generalizing es with
  | nil => simp
  | cons a rest ih =>
    cases es with
    | nil => simp [covered] at valid
    | cons e es =>
      have parts := (Bool.and_eq_true _ _).mp valid
      intro x hx
      rcases List.mem_cons.mp hx with rfl | later
      · exact ⟨e,parts.1⟩
      · exact ih parts.2 x later

private theorem directly_absent {cells : Family} {a b : Offer}
    (check : (a.1 == b.1) || !(Support.compatible a.2 b.2) = true) :
    (a,b) ∉ (close cells).2 := by
  intro live
  have old : (a,b) ∈ initial cells := (iterate_sublist (cells,initial cells) _).subset live
  obtain ⟨_,_,groups,colors⟩ := (initial_exact cells a b).mp old
  have compat := (Support.compatible_exact _ _).mpr colors
  simp [groups,compat] at check

private theorem supportedBy_sound {cells : Family} {catalog : Array Offer}
    {rules : Array Rule} {i : Nat} {link : Link} {ref : Option Nat}
    (prior : ∀ j < i, ∀ r, rules[j]? = some r → decoded catalog r ∉ (close cells).2)
    (valid : supportedBy catalog rules i link ref = true) : link ∉ (close cells).2 := by
  cases ref with
  | none =>
    obtain ⟨a,b⟩ := link
    exact directly_absent valid
  | some j =>
    have checks := (Bool.and_eq_true _ _).mp valid
    cases lookup : rules[j]? with
    | none => simp [lookup] at checks
    | some r =>
      have eq : decoded catalog r = link := by simpa [lookup] using checks.2
      rw [← eq]
      exact prior j (of_decide_eq_true checks.1) r lookup

theorem verify_sound {cells : Family} {catalog : Array Offer} {rules : Array Rule}
    (yes : verify cells catalog rules = true) (i : Nat) (r : Rule)
    (chosen : rules[i]? = some r) : decoded catalog r ∉ (close cells).2 := by
  induction i using Nat.strong_induction_on generalizing r with
  | ind i ih =>
    let a := (decoded catalog r).1
    let b := (decoded catalog r).2
    have bound : i < rules.size := by
      by_contra danger
      rw [Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt danger)] at chosen
      contradiction
    have guard := List.all_eq_true.mp yes i (List.mem_range.mpr bound)
    have test : validates cells catalog rules i r = true := by simpa [chosen] using guard
    have facts : ((r.via ∈ cells ∧ r.via.1 ≠ a.1) ∧ r.via.1 ≠ b.1) ∧
        covered (fun c e => supportedBy catalog rules i ((if e.1 then b else a),c) e.2)
          (offers r.via) r.witnesses = true := by
      simpa only [validates,a,b,List.contains_iff_mem,bne_iff_ne,Bool.and_eq_true] using test
    intro live
    have linked : (a,b) ∈ (close cells).2 := live
    obtain ⟨c,hc,ac,bc⟩ := close_supported linked facts.1.1.1 facts.1.1.2 facts.1.2
    obtain ⟨e,checked⟩ := covered_witness facts.2 c hc
    have absent := supportedBy_sound (cells := cells) ih checked
    cases direction : e.1
    · exact absent (by simpa [direction] using ac)
    · exact absent (by simpa [direction] using bc)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.IndexedAbsence
