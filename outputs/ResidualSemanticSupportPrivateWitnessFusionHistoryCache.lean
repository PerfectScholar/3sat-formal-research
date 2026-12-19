import ResidualSemanticSupportPrivateWitnessFusionHistoryNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History

open Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

abbrev Reached := Layout × Nat

def admitPrefixes (cap : Nat) (xs : List Reached) : List Layout :=
  (xs.filter fun x => decide (x.2 ≤ cap)).map Prod.fst

def retain (e : Layout) (work : List Layout) : List Layout :=
  if work.any (sameLayout e) then work else e :: work

def compact (xs : List Layout) : List Layout := xs.foldr retain []

theorem compact_sublist (xs : List Layout) : (compact xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons a xs ih =>
    change (retain a (compact xs)).Sublist (a :: xs)
    by_cases yes : (compact xs).any (sameLayout a) = true
    · simpa [retain,yes] using ih.cons a
    · simpa [retain,yes] using ih.cons_cons a

private theorem same_layout_refl (es : Layout) : sameLayout es es = true := by
  simp only [sameLayout,Bool.and_eq_true,List.all_eq_true,List.any_eq_true]
  have each (a : Entry) : sameEntry a a = true := by simp [sameEntry,sameKeys]
  exact ⟨fun a ha => ⟨a,ha,each a⟩,fun a ha => ⟨a,ha,each a⟩⟩

theorem compact_representative {xs : List Layout} {es : Layout} (h : es ∈ xs) :
    ∃ fs ∈ compact xs, sameLayout es fs = true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    change ∃ fs ∈ retain a (compact xs), sameLayout es fs = true
    by_cases yes : (compact xs).any (sameLayout a) = true
    · rw [retain,ite_eq_left yes]
      rcases List.mem_cons.mp h with rfl | later
      · exact List.any_eq_true.mp yes
      · exact ih later
    · rw [retain,ite_eq_right yes]
      rcases List.mem_cons.mp h with rfl | later
      · exact ⟨es,List.mem_cons_self,same_layout_refl es⟩
      · obtain ⟨fs,found,matchLayout⟩ := ih later
        exact ⟨fs,List.mem_cons_of_mem _ found,matchLayout⟩

def compactFrontier (cap : Nat) (xs : List Reached) : List Layout := compact (admitPrefixes cap xs)

theorem compact_frontier_routes {ts : State} {cap : Nat} {xs : List Reached} {b : Bool}
    (checked : ∀ x ∈ xs, From ts x.1) :
    (∃ es ∈ compactFrontier cap xs, BoundedRoute cap es b) ↔
      ∃ x ∈ xs, x.2 ≤ cap ∧ BoundedRoute cap x.1 b := by
  constructor
  · rintro ⟨es,he,route⟩
    have admitted := (compact_sublist _).subset he
    obtain ⟨x,candidate,rfl⟩ := List.mem_map.mp admitted
    obtain ⟨hx,fits⟩ := List.mem_filter.mp candidate
    exact ⟨x,hx,of_decide_eq_true fits,route⟩
  · rintro ⟨x,hx,fits,route⟩
    have before : x.1 ∈ admitPrefixes cap xs :=
      List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true fits⟩,rfl⟩
    obtain ⟨fs,kept,paired⟩ := compact_representative before
    have ready : From ts fs := by
      have belonged := (compact_sublist _).subset kept
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp belonged
      exact checked y (List.mem_filter.mp hy).1
    exact ⟨fs,kept,(checked_routes (checked x hx) ready paired).mp route⟩

private abbrev U := encUnary
private abbrev L := encLayout
private abbrev LS := encList L
private abbrev R := encPair L U
private abbrev RS := encList R

private theorem retain_poly :
    ComputableInPolyTime (fun p : Layout × List Layout => retain p.1 p.2) (encPair L LS) LS := by
  let rest := snd L LS
  let fresh := fst L LS
  let data := (fst (encPair L LS) L).fst'.prod (snd (encPair L LS) L)
  let present := anyWithInput (test := fun (p : Layout × List Layout) e => sameLayout p.1 e)
    rest (same_layout_poly.comp data)
  exact present.ite rest (cons' fresh rest)

attribute [local irreducible] retain in
theorem compact_poly : ComputableInPolyTime compact LS LS := by
  let state := encPair encBool LS
  let move := retain_poly.comp ((snd state L).prod (fst state L).snd')
  have grow : PolyBounded (fun es => (LS es).length) (fun es => 2 * (LS es).length + 1) :=
    (PolyBounded.const 2 |>.mul PolyBounded.self).add (PolyBounded.const 1)
  have folded := foldlWith_of_bounded_growth (step := fun (_ : Bool) qs x => retain x qs)
    (const false) (listReverse L) (const []) move grow (by
    intro xs qs x seen
    have bound := length_le_encList_of_mem L (List.mem_reverse.mp seen)
    by_cases yes : qs.any (sameLayout x) = true
    · simp [retain,yes]
    · rw [retain,ite_eq_right yes]
      change (encList L (x :: qs)).length ≤
        (encList L qs).length + (2 * (encList L xs).length + 1)
      simp only [encList_cons,List.length_append,length_frame]
      omega)
  apply folded.of_enc_eq
  intro xs
  simp [compact]

theorem admit_prefixes_poly :
    ComputableInPolyTime (fun p : Nat × List Reached => admitPrefixes p.1 p.2)
      (encPair U RS) LS := by
  let cost := (snd (encPair U RS) R).snd'
  let cap := (fst (encPair U RS) R).fst'
  let small := filterWithInput (test := fun (p : Nat × List Reached) x => decide (x.2 ≤ p.1))
    (snd U RS) (unary_le' cost cap)
  exact (map (fst L U)).comp small

theorem compact_frontier_poly :
    ComputableInPolyTime (fun p : Nat × List Reached => compactFrontier p.1 p.2)
      (encPair U RS) LS := compact_poly.comp admit_prefixes_poly

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History
