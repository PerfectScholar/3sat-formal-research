import ResidualColourPaletteBoundaryCompactGeometry
import ResidualColourPaletteBoundaryRelabel

namespace CanonicalResidual.ColourApexFold.PaletteBoundary

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open TerminalPadding.PairBank.Choice
open PalettePaths (AdjacencyImage Listed)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)

private abbrev EncGraph := encPair (encList encNat) (encList (encPair encNat encNat))

private theorem member_le_sum {xs : List Nat} {x : Nat} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · have lower := ih h
      simp only [List.sum_cons]
      omega

private theorem extend_live_rename {g h : Graph} {read : Nat → Nat}
    (names : Listed read g.1 h.1)
    (inj : ∀ a ∈ g.1,∀ b ∈ g.1,read a = read b → a = b)
    (adj : ∀ a ∈ g.1,∀ b ∈ g.1,adjacent h (read a) (read b) = adjacent g a b) :
    ∃ move,AdjacencyImage g h move := by
  let move (x : Nat) := if x ∈ g.1 then read x else h.1.sum + x + 1
  have on {x : Nat} (hx : x ∈ g.1) : move x = read x := by simp [move,hx]
  have bounded {x : Nat} (hx : x ∈ g.1) : read x ≤ h.1.sum := member_le_sum (names.lower hx)
  refine ⟨move,⟨?_,?_,?_⟩⟩
  · intro x y eq
    by_cases hx : x ∈ g.1
    · by_cases hy : y ∈ g.1
      · exact inj x hx y hy ((on hx).symm.trans (eq.trans (on hy)))
      · have le := bounded hx
        simp only [on hx,move,hy,ite_false] at eq
        omega
    · by_cases hy : y ∈ g.1
      · have le := bounded hy
        simp only [on hy,move,hx,ite_false] at eq
        omega
      · simp only [move,hx,hy,ite_false] at eq
        omega
  · intro y
    constructor
    · intro hy
      obtain ⟨x,hx,eq⟩ := (names y).mp hy
      exact ⟨x,hx,eq.trans (on hx).symm⟩
    · rintro ⟨x,hx,rfl⟩
      rw [on hx]
      exact names.lower hx
  · intro x hx y hy
    rw [on hx,on hy]
    exact adj x hx y hy

def graphSummary (g : Graph) : Option (CNF Nat) :=
  (PalettePaths.condenseRegularized g).bind (discover 8 3)

def observedSummary (f : CNF Nat) : Option (CNF Nat) :=
  graphSummary (CrownSideRegularize.observedInput f).1

theorem discovered_width {g : Graph} {m k : Nat} {s : CNF Nat} (hit : discover m k g = some s) :
    ∀ c ∈ s,c.length ≤ max 2 k := by
  obtain ⟨_,_,compiled⟩ := List.exists_of_findSome?_eq_some hit
  exact compile_width compiled

theorem graph_summary_exact {g : Graph} {s : CNF Nat} (hit : graphSummary g = some s) :
    s.Satisfiable ↔ Colourable g 3 := by
  cases reduced : PalettePaths.condenseRegularized g with
  | none => simp [graphSummary,reduced] at hit
  | some g' =>
    have found : discover 8 3 g' = some s := by simpa [graphSummary,reduced] using hit
    exact (discover_exact found).trans (PalettePaths.condense_regularized_exact reduced)

theorem graph_summary_width {g : Graph} {s : CNF Nat} (hit : graphSummary g = some s) :
    ∀ c ∈ s,c.length ≤ 3 := by
  cases reduced : PalettePaths.condenseRegularized g with
  | none => simp [graphSummary,reduced] at hit
  | some g' =>
    have found : discover 8 3 g' = some s := by simpa [graphSummary,reduced] using hit
    exact discovered_width found

set_option maxRecDepth 5000 in
attribute [local irreducible] CrownSideRegularize.observedInput PalettePaths.condenseRegularized compactAttack in
theorem observed_recovered_compact_image (f : CNF Nat) :
    ∃ g code,PalettePaths.condenseRegularized (CrownSideRegularize.observedInput f).1 = some g ∧
      AdjacencyImage (compactInput f).1 g code := by
  obtain ⟨g,found,_,_⟩ := PalettePaths.regularized_condenses f
  obtain ⟨code,names,inj,adj⟩ := PalettePaths.regularized_recovers_compact f found
  obtain ⟨move,img⟩ := extend_live_rename names inj adj
  exact ⟨g,move,found,img⟩

set_option maxRecDepth 5000 in
attribute [local irreducible] CrownSideRegularize.observedInput PalettePaths.condenseRegularized compactAttack in
theorem observed_summary_total {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∃ s,observedSummary f = some s := by
  obtain ⟨g,code,found,img⟩ := observed_recovered_compact_image f
  obtain ⟨s,hs⟩ := discover_image img (CompactGeometry.compact_triangle f)
    (fun _ hr => CompactGeometry.compact_capacity width hr)
  exact ⟨s,by simp [observedSummary,graphSummary,found,hs]⟩

theorem observed_summary_exact {f s : CNF Nat} (hit : observedSummary f = some s) :
    s.Satisfiable ↔ f.Satisfiable :=
  (graph_summary_exact hit).trans (CrownSideRegularize.observed_exact f)

theorem observed_summary_width {f s : CNF Nat} (hit : observedSummary f = some s) :
    ∀ c ∈ s,c.length ≤ 3 := graph_summary_width hit

attribute [local irreducible] ComputableInPolyTime encPair encList encOption PalettePaths.condenseRegularized in
theorem graph_summary_poly : ComputableInPolyTime graphSummary EncGraph (encOption encCNF) :=
  (optionElimWithInput (body := fun (_ : Graph) h => discover 8 3 h) PalettePaths.condense_regularized_poly
    (const (encOut := encOption encCNF) none) ((discover_poly 8 3).comp (snd EncGraph EncGraph))).of_enc_eq
      (fun g => by cases cond : PalettePaths.condenseRegularized g <;> simp [graphSummary,cond])

set_option maxRecDepth 6000 in
attribute [local irreducible] ComputableInPolyTime encPair encList encOption CrownSideRegularize.observedInput in
theorem observed_summary_poly : ComputableInPolyTime observedSummary encCNF (encOption encCNF) := by
  have observedGraph : ComputableInPolyTime (fun f => (CrownSideRegularize.observedInput f).1) encCNF EncGraph :=
    (fst EncGraph encNat).comp CrownSideRegularize.observed_poly
  exact graph_summary_poly.comp observedGraph

def summaryOf (f : CNF Nat) : CNF Nat := (observedSummary (toThreeSAT f)).getD [[]]

private theorem normal_width (f : CNF Nat) : ∀ c ∈ toThreeSAT f,c.length ≤ 3 := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
  simpa using CNF.length_le_three_of_mem_to3CNF hd

theorem summary_of_width (f : CNF Nat) : ∀ c ∈ summaryOf f,c.length ≤ 3 := by
  obtain ⟨s,hs⟩ := observed_summary_total (normal_width f)
  simpa [summaryOf,hs] using observed_summary_width hs

theorem summary_of_exact (f : CNF Nat) : (summaryOf f).Satisfiable ↔ f.Satisfiable := by
  obtain ⟨s,hs⟩ := observed_summary_total (normal_width f)
  have bridge : (toThreeSAT f).Satisfiable ↔ f.Satisfiable :=
    ((and_iff_right (normal_width f)).symm.trans (mem_ThreeSAT_toThreeSAT_iff f))
  simpa [summaryOf,hs] using (observed_summary_exact hs).trans bridge

set_option maxRecDepth 6000 in
attribute [local irreducible] ComputableInPolyTime encPair encList encOption observedSummary toThreeSAT in
theorem summary_of_poly : ComputableInPolyTime summaryOf encCNF encCNF := by
  have emits : ComputableInPolyTime (observedSummary ∘ toThreeSAT) encCNF (encOption encCNF) :=
    observed_summary_poly.comp computableInPolyTime_toThreeSAT
  exact optionGetDWithInput emits (const (encOut := encCNF) [[]])

def SummarySAT : Set (CNF Nat) := {s | (∃ f,summaryOf f = s) ∧ s.Satisfiable}

theorem summary_np_hard : NPHard encCNF SummarySAT := by
  refine CookLevin.SAT_npComplete.2.trans ⟨summaryOf,summary_of_poly,?_⟩
  intro f
  exact mem_SAT.trans ((and_iff_right ⟨f,rfl⟩).trans (summary_of_exact f)).symm

theorem P_eq_NP_of_summary_decider (decideSummary : CNF Nat → Bool)
    (poly : ComputableInPolyTime decideSummary encCNF encBool)
    (correct : ∀ f : CNF Nat,decideSummary (summaryOf f) = true ↔ (summaryOf f).Satisfiable)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply CookLevin.SAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact mem_P.mpr ⟨decideSummary ∘ summaryOf,poly.comp summary_of_poly,
    fun f => mem_SAT.trans (((correct f).trans (summary_of_exact f)).symm)⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary
