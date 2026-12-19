import ResidualColourPairLearnedSign

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign

open Erase (Pattern inspect erase)
open PairBoundary (Hue allows)
open SignedTwin (Boundary equality)
open SignedDominance (rep repWith roots quotient retained moved)

def book (p : Pattern) : List Edge :=
  let b := learned p
  let ps := roots b
  p.1.1.map fun x => (x,repWith b ps x)

def choose (p : Pattern) : Option Graph := SignedTwin.finish (p.1,book p)

def attempt (q : Graph × Nat) : Option Graph :=
  let p := inspect q
  if shape p then choose p else none

def scan (g : Graph) : Option Graph :=
  let h := PairQuotient.normalize g
  h.1.findSome? fun v => attempt (h,v)

def answerGraph (g : Graph) : Option Bool := (scan g).bind SignedTwin.reducedAnswer

private theorem recolour_valid {p : Pattern} {f : Nat → Hue} {h : Hue}
    (proper : Proper (erase p) f) (supports : ∀ e ∈ table p,allows f e h) :
    Proper (erase p) (f ∘ rep (learned p)) ∧ ∀ e ∈ table p,allows (f ∘ rep (learned p)) e h := by
  let b := learned p
  have suit := learned_odd_valid proper supports
  have compatible := learned_even_valid proper supports
  constructor
  · intro u hu v hv edge
    exact suit _ (List.mem_filter.mp (SignedDominance.rep_valid (b := b) hu).1).1
      _ (List.mem_filter.mp (SignedDominance.rep_valid (b := b) hv).1).1
      (SignedDominance.rep_odd (b := b) hu hv (learned_odd_extends hu hv edge))
  · intro e used
    obtain ⟨hu,hv⟩ := table_names used
    have cond : SignedDominance.closedEven b e.1 e.2 = true :=
      Bool.or_eq_true_iff.mpr (.inr (learned_even_extends used))
    rcases Bool.or_eq_true_iff.mp (SignedDominance.rep_even (b := b) hu hv cond) with same | yes
    · exact .inl (congrArg f (beq_iff_eq.mp same))
    · rcases adjacent_iff.mp yes with forward | reverse
      · exact compatible _ forward
      · rcases compatible _ reverse with eq | left | right
        · exact .inl eq.symm
        · exact .inr (.inr left)
        · exact .inr (.inl right)

theorem lookup_agrees (p : Pattern) (x : Nat) : SignedTwin.lookup (book p) x = rep (learned p) x := by
  by_cases live : x ∈ p.1.1
  · exact TileKeys.lookup_map x _ live
  · have notExterior : x ∉ (erase p).1 := fun yes => live (Erase.erase_mem.mp yes).1
    have empty : (book p).find? (fun r => r.1 == x) = none := by
      apply List.find?_eq_none.mpr
      intro r used equal
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp used
      exact live (beq_iff_eq.mp equal ▸ hv)
    rw [SignedDominance.rep_outside (b := learned p) notExterior]
    simp [SignedTwin.lookup,TileKeys.lookup,empty]

theorem choose_eq (p : Pattern) :
    choose p = if moved p.1 (learned p) then some (PairQuotient.normalize (quotient p.1 (learned p))) else none := by
  have sameFilter : SignedTwin.stableName (book p) = retained (learned p) :=
    funext fun x => by simp only [SignedTwin.stableName,SignedDominance.retained,lookup_agrees]
  simp only [choose,SignedTwin.finish,SignedTwin.emit,sameFilter,lookup_agrees,SignedDominance.moved,SignedDominance.quotient]; rfl

private theorem rep_live {p : Pattern} {x : Nat} (live : x ∈ p.1.1) :
    rep (learned p) x ∈ (quotient p.1 (learned p)).1 := by
  have inside : rep (learned p) x ∈ p.1.1 := by
    by_cases yes : x ∈ (erase p).1
    · exact (Erase.erase_mem.mp (List.mem_filter.mp (SignedDominance.rep_valid (b := learned p) yes).1).1).1
    · exact (SignedDominance.rep_outside (b := learned p) yes).symm ▸ live
  exact List.mem_filter.mpr ⟨inside,beq_iff_eq.mpr (SignedDominance.rep_fixed (learned p) x)⟩

theorem quotient_exact {g : Graph} {seed : Nat} (live : seed ∈ g.1)
    (scopeOk : PairQuotient.ScopedEdges g) (width : shape (inspect (g,seed)) = true) :
    Colourable (quotient g (learned (inspect (g,seed)))) 3 ↔ Colourable g 3 := by
  let p := inspect (g,seed)
  let b := learned p
  constructor
  · rintro ⟨f,proper⟩
    refine ⟨f ∘ rep b,fun u hu v hv edge => proper _ (rep_live (p := p) hu) _ (rep_live (p := p) hv) ?_⟩
    exact adjacent_iff.mpr ((adjacent_iff.mp edge).imp List.mem_map_of_mem List.mem_map_of_mem)
  · rintro ⟨f,proper⟩
    obtain ⟨outside,h,works⟩ := (models_exact live width f).mp ⟨f,proper,fun _ _ => rfl⟩
    obtain ⟨paint,supports⟩ := recolour_valid outside works
    obtain ⟨after,well,agree⟩ := (models_exact live width (f ∘ rep b)).mpr ⟨paint,h,supports⟩
    have stays (x : Nat) : after (rep b x) = after x := by
      by_cases there : x ∈ (erase p).1
      · rw [agree _ (List.mem_filter.mp (SignedDominance.rep_valid (b := b) there).1).1,agree _ there]
        exact congrArg f (SignedDominance.rep_fixed b x)
      · exact congrArg after (SignedDominance.rep_outside there)
    have direct (u v : Nat) (used : (u,v) ∈ (quotient g b).2) : after u ≠ after v := by
      obtain ⟨e,he,same⟩ := List.mem_map.mp used
      obtain ⟨a,c⟩ := scopeOk e he
      obtain ⟨left,right⟩ := Prod.mk.inj same
      rw [← left,← right,stays,stays]
      exact well _ a _ c (adjacent_iff.mpr (.inl he))
    refine ⟨after,fun u _ v _ adjacentFound => ?_⟩
    rcases adjacent_iff.mp adjacentFound with forward | back
    · exact direct u v forward
    · exact (direct v u back).symm

theorem attempt_exact {g out : Graph} {seed : Nat} (live : seed ∈ g.1)
    (scopeOk : PairQuotient.ScopedEdges g) (found : attempt (g,seed) = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  change (if shape (inspect (g,seed)) then choose (inspect (g,seed)) else none) = some out at found
  split at found
  · rename_i good
    rw [choose_eq] at found
    split at found
    · obtain rfl := Option.some.inj found
      exact (PairQuotient.normalize_exact ..).trans (quotient_exact live scopeOk good)
    · contradiction
  · contradiction

theorem attempt_shrinks {g out : Graph} {seed : Nat} (found : attempt (g,seed) = some out) :
    out.1.length < g.1.length := by
  change (if shape (inspect (g,seed)) then choose (inspect (g,seed)) else none) = some out at found
  split at found
  · rw [choose_eq] at found
    split at found
    · rename_i someMoved
      obtain rfl := Option.some.inj found
      obtain ⟨v,used,gone⟩ := List.any_eq_true.mp someMoved
      exact List.length_filter_lt_length_iff_exists.mpr ⟨v,used,by simpa using gone⟩
    · contradiction
  · contradiction

theorem scan_exact {g out : Graph} (found : scan g = some out) :
    Colourable out 3 ↔ Colourable g 3 := by
  obtain ⟨_,live,test⟩ := List.exists_of_findSome?_eq_some found
  exact (attempt_exact live (PairQuotient.normalize_scoped _) test).trans (PairQuotient.normalize_exact ..)

theorem scan_shrinks {g out : Graph} (found : scan g = some out) :
    out.1.length < g.1.length := by
  obtain ⟨_,_,test⟩ := List.exists_of_findSome?_eq_some found
  exact attempt_shrinks (g := PairQuotient.normalize g) test

theorem answer_graph_exact {g : Graph} {b : Bool} (result : answerGraph g = some b) :
    b = true ↔ Colourable g 3 := by
  cases found : scan g with
  | none => simp [answerGraph,found] at result
  | some out =>
    have ready : SignedTwin.reducedAnswer out = some b := by simpa [answerGraph,found] using result
    exact (SignedTwin.reduced_answer_exact ready).trans (scan_exact found)

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.LearnedSign
