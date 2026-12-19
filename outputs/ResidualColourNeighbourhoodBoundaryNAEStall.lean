import ResidualColourNeighbourhoodBoundaryNAEImage
import ResidualTernaryAffineFanoTwoOmission

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (key)
open CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks.OnePin.PrivateStar.DoubleOmission (affine_xor_three)
open NeighbourhoodBoundary.Affine (encodeSummary readPaint paintBits bitLabels)

set_option maxRecDepth 18000
set_option maxHeartbeats 1550000

def canonical (a : Nat → Bool) : Nat → Bool := paintBits (signedPaint a)

private theorem canonical_bit (a : Nat → Bool) (n : Nat) :
    canonical a n = if n%3 = 1 then (if (n/3)%3 = 1 then !(a (n/3/3)) else a (n/3/3)) else false := by
  let w : Bool := if (n/3)%3 = 1 then !(a (n/3/3)) else a (n/3/3)
  have first : (decide (bitColour w = 1) : Bool) = w := by cases w <;> decide
  have second : (decide (bitColour w = 2) : Bool) = false := by cases w <;> decide
  change ((decide (n%3 = 1) && decide (bitColour w = 1)) ||
    (decide (n%3 = 2) && decide (bitColour w = 2))) = (if n%3 = 1 then w else false)
  rw [first,second,Bool.and_false,Bool.or_false]
  by_cases h : n%3 = 1 <;> simp [h]

private theorem canonical_paint (a : Nat → Bool) : readPaint (canonical a) = signedPaint a := by
  funext v
  have lo : (3*v+1)%3 = 1 := by omega
  have hi : (3*v+2)%3 = 2 := by omega
  have q : (3*v+1)/3 = v := by omega
  simp [readPaint,bitLabels,key,canonical_bit,lo,hi,q,signedPaint,bitColour]

theorem site_support {site : Site} {a : Nat → Bool} (legal : ColourApexFold.SquareParityPadding.Scoped site.1)
    (portsHere : site.2 ⊆ site.1.1) :
    SignedCoverStream.value (canonical a) (siteTable site) ≠ 0 ↔ LocalFit site (signedPaint a) := by
  rw [siteTable,from_systems_support]
  constructor
  · rintro ⟨F,used,on⟩
    obtain ⟨r,present,rfl⟩ := List.mem_map.mp used
    apply (summaries_exact legal portsHere _).mp
    refine ⟨r,present,?_⟩
    rw [← canonical_paint a]
    exact NeighbourhoodBoundary.Affine.encode_summary_reads (NeighbourhoodBoundary.Affine.summaries_regular present) on
  · intro on
    obtain ⟨r,present,fits⟩ := (summaries_exact legal portsHere _).mpr on
    exact ⟨encodeSummary site.2 r,List.mem_map_of_mem present,
      NeighbourhoodBoundary.Affine.encode_summary_lifts (NeighbourhoodBoundary.Affine.summaries_regular present) fits⟩

private def toggle (a : Nat → Bool) (x : Nat) (v : Nat) : Bool := a v + decide (v = x)

private theorem toggle_read (a : Nat → Bool) (x : Nat) (l : Literal Nat) :
    l.eval (toggle a x) = if l.1 = x then !(l.eval a) else l.eval a := by
  rcases l with ⟨v,b⟩
  by_cases hit : v = x
  · subst v
    cases b <;> simp [toggle,Literal.eval,Bool.add_eq_xor]
  · simp [toggle,hit,Literal.eval,Bool.add_eq_xor]

private theorem xor_read (a : Nat → Bool) (x y n : Nat) :
    canonical a n = canonical (toggle a x) n + canonical (toggle a y) n +
      canonical (toggle (toggle a x) y) n := by
  have finite : ∀ u p q : Bool,
      (u = (u+p) + (u+q) + (u+p+q)) ∧
        ((!u) = (!(u+p)) + (!(u+q)) + (!(u+p+q))) := by decide
  simp only [canonical_bit,toggle]
  by_cases yes : n%3 = 1
  · simp only [yes,ite_true]
    by_cases negated : n/3%3 = 1
    · simp only [negated,ite_true]
      exact (finite _ _ _).2
    · simp only [negated,ite_false]
      exact (finite _ _ _).1
  · simp [yes,Bool.zero_eq_false]

private theorem all_clause_hull {F : Equations} {l m n : Literal Nat}
    (lm : l.1 ≠ m.1) (ln : l.1 ≠ n.1) (mn : m.1 ≠ n.1)
    (contains : ∀ b : Nat → Bool, LocalFit (triangleSite (clausePorts [l,m,n])) (signedPaint b) →
      F.Holds (canonical b)) (a : Nat → Bool) : F.Holds (canonical a) := by
  by_cases same : l.eval a = m.eval a ∧ m.eval a = n.eval a
  · let x := l.1
    let y := m.1
    have different (b : Bool) : (!b) ≠ b := by cases b <;> decide
    have equal : l.eval a = n.eval a := same.1.trans same.2
    have first : ¬ (l.eval (toggle a x) = m.eval (toggle a x) ∧
        m.eval (toggle a x) = n.eval (toggle a x)) := by
      intro h
      have pin := h.1.trans h.2
      rw [toggle_read,toggle_read,ite_eq_left (show l.1 = x from rfl),
        ite_eq_right (show n.1 ≠ x from Ne.symm ln),equal] at pin
      exact different _ pin
    have second : ¬ (l.eval (toggle a y) = m.eval (toggle a y) ∧
        m.eval (toggle a y) = n.eval (toggle a y)) := by
      intro h
      have pin := h.2
      rw [toggle_read,toggle_read,ite_eq_left (show m.1 = y from rfl),
        ite_eq_right (show n.1 ≠ y from Ne.symm mn),same.2] at pin
      exact different _ pin
    have both : ¬ (l.eval (toggle (toggle a x) y) = m.eval (toggle (toggle a x) y) ∧
        m.eval (toggle (toggle a x) y) = n.eval (toggle (toggle a x) y)) := by
      intro h
      have pin := h.1.trans h.2
      rw [toggle_read (toggle a x) y l,toggle_read (toggle a x) y n,
        ite_eq_right (show l.1 ≠ y from lm),ite_eq_right (show n.1 ≠ y from Ne.symm mn),
        toggle_read a x l,toggle_read a x n,ite_eq_left (show l.1 = x from rfl),
        ite_eq_right (show n.1 ≠ x from Ne.symm ln),equal] at pin
      exact different _ pin
    have h₁ := contains _ ((signed_triangle_support (toggle a x) l m n).mpr first)
    have h₂ := contains _ ((signed_triangle_support (toggle a y) l m n).mpr second)
    have h₃ := contains _ ((signed_triangle_support (toggle (toggle a x) y) l m n).mpr both)
    exact fun e used => affine_xor_three (fun n _ => xor_read a x y n) (h₁ e used) (h₂ e used) (h₃ e used)
  · exact contains a ((signed_triangle_support a l m n).mpr same)

theorem all_site_consequences {f : CNF Nat} (width : f.IsExactThreeDistinct) {s : Site}
    (used : s ∈ image f) {F : Equations}
    (contains : ∀ b : Nat → Bool, LocalFit s (signedPaint b) → F.Holds (canonical b)) (a : Nat → Bool) :
    F.Holds (canonical a) := by
  rcases List.mem_cons.mp used with rfl | tail
  · exact contains a (signed_palette_support a _)
  · rcases List.mem_append.mp tail with wire | clause
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp wire
      exact contains a (signed_wire_support a v)
    · obtain ⟨c,present,rfl⟩ := List.mem_map.mp clause
      obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp (width c present).1
      have unique := (width [l,m,n] present).2
      have apart : l.1 ≠ m.1 ∧ l.1 ≠ n.1 ∧ m.1 ≠ n.1 := by simpa [List.nodup_cons,and_assoc] using unique
      exact all_clause_hull apart.1 apart.2.1 apart.2.2 contains a

def SiteConsequences (sites : Bank) : Prop :=
  ∀ s ∈ sites, ∀ F : Equations,
    (∀ b : Nat → Bool, LocalFit s (signedPaint b) → F.Holds (canonical b)) →
      ∀ a : Nat → Bool, F.Holds (canonical a)

theorem common_base_of_site_consequences {sites : Bank}
    (legal : ∀ s ∈ sites, ColourApexFold.SquareParityPadding.Scoped s.1 ∧ s.2 ⊆ s.1.1)
    (closure : SiteConsequences sites) (a : Nat → Bool) :
    (commonBase (sites.map siteTable)).Holds (canonical a) := by
  intro e used
  obtain ⟨t,seen,kept⟩ := List.mem_flatMap.mp used
  obtain ⟨s,present,rfl⟩ := List.mem_map.mp seen
  obtain ⟨scope,here⟩ := legal s present
  have holder := closure s present _
    (fun b yes => Envelope.join_contains (siteTable s) (canonical b) ((site_support scope here).mpr yes)) a
  exact holder e kept

theorem affine_round_of_site_consequences {sites : Bank}
    (legal : ∀ s ∈ sites, ColourApexFold.SquareParityPadding.Scoped s.1 ∧ s.2 ⊆ s.1.1)
    (closure : SiteConsequences sites) {b : Equations}
    (baseWords : ∀ a : Nat → Bool, b.Holds (canonical a)) (a : Nat → Bool) :
    (joined b (refine b (sites.map siteTable))).Holds (canonical a) := by
  apply (holds_append ..).mpr
  refine ⟨baseWords a,?_⟩
  intro e used
  obtain ⟨r,seen,kept⟩ := List.mem_flatMap.mp used
  obtain ⟨t,present,rfl⟩ := List.mem_map.mp seen
  obtain ⟨s,inBank,rfl⟩ := List.mem_map.mp present
  obtain ⟨scope,here⟩ := legal s inBank
  have holder := closure s inBank _
    (fun w yes => compress_contains (condition b (siteTable s)) (canonical w)
      ((condition_support ..).mpr ⟨baseWords w,(site_support scope here).mpr yes⟩)) a
  exact holder e kept

private abbrev tables (f : CNF Nat) := (image f).map siteTable

private theorem image_has_site_consequences {f : CNF Nat} (width : f.IsExactThreeDistinct) :
    SiteConsequences (image f) :=
  fun _ used _ => all_site_consequences width used

theorem common_base_keeps_every_source_word {f : CNF Nat} (width : f.IsExactThreeDistinct) (a : Nat → Bool) :
    (commonBase (tables f)).Holds (canonical a) :=
  common_base_of_site_consequences (encoded_bank_legal f) (image_has_site_consequences width) a

theorem affine_round_preserves_source_words {f : CNF Nat} (width : f.IsExactThreeDistinct) {b : Equations}
    (baseWords : ∀ a : Nat → Bool, b.Holds (canonical a)) (a : Nat → Bool) :
    (joined b (refine b (tables f))).Holds (canonical a) :=
  affine_round_of_site_consequences (encoded_bank_legal f) (image_has_site_consequences width) baseWords a

theorem some_uniform_word {f : CNF Nat} (width : f.IsExactThreeDistinct) {c : Clause Nat} (used : c ∈ f) :
    ∃ a, ¬ LocalFit (triangleSite (clausePorts c)) (signedPaint a) := by
  obtain ⟨l,m,n,rfl⟩ := List.length_eq_three.mp (width c used).1
  have unique := (width [l,m,n] used).2
  have apart : l.1 ≠ m.1 ∧ l.1 ≠ n.1 ∧ m.1 ≠ n.1 := by simpa [List.nodup_cons,and_assoc] using unique
  let a (v : Nat) := if v = l.1 then l.2 else if v = m.1 then m.2 else n.2
  have h₁ : a l.1 = l.2 := by simp [a]
  have h₂ : a m.1 = m.2 := by simp [a,Ne.symm apart.1]
  have h₃ : a n.1 = n.2 := by simp [a,Ne.symm apart.2.1,Ne.symm apart.2.2]
  have eval (l : Literal Nat) (h : a l.1 = l.2) : l.eval a = true := by
    simp [Literal.eval,h]
  exact ⟨a,fun good => ((signed_triangle_support a l m n).mp good)
    ⟨(eval l h₁).trans (eval m h₂).symm,(eval m h₂).trans (eval n h₃).symm⟩⟩

theorem context_of_site_consequences_stays_undecided {sites : Bank}
    (legal : ∀ s ∈ sites, ColourApexFold.SquareParityPadding.Scoped s.1 ∧ s.2 ⊆ s.1.1)
    (closure : SiteConsequences sites) {s : Site} (present : s ∈ sites)
    {a : Nat → Bool} (bad : ¬ LocalFit s (signedPaint a))
    {b : Equations} (baseWords : ∀ a : Nat → Bool, b.Holds (canonical a)) :
    fromBase b (sites.map siteTable) = none := by
  let reports := refine b (sites.map siteTable)
  have ready : XORSAT.solve b = true := (XORSAT.solve_eq_true_iff _).mpr
    ⟨canonical (fun _ => false),baseWords _⟩
  have result : XORSAT.solve (joined b reports) = true := (XORSAT.solve_eq_true_iff _).mpr
    ⟨canonical (fun _ => false),affine_round_of_site_consequences legal closure baseWords _⟩
  let r := compress (condition b (siteTable s))
  have rIn : r ∈ reports := List.mem_map_of_mem (List.mem_map_of_mem present)
  have inHull : r.1.Holds (canonical a) := fun e he =>
    ((holds_append ..).mp (affine_round_of_site_consequences legal closure baseWords a)).2 e
      (List.mem_flatMap.mpr ⟨r,rIn,he⟩)
  have noFlag : reports.all Prod.snd ≠ true := by
    intro allGood
    have flag : r.2 = true := List.all_eq_true.mp allGood r rIn
    have conditioned : SignedCoverStream.value (canonical a) (condition b (siteTable s)) ≠ 0 :=
      (compress_exact flag _).mp inHull
    have yes := ((condition_support b (siteTable s) (canonical a)).mp conditioned).2
    obtain ⟨scope,here⟩ := legal s present
    exact bad ((site_support scope here).mp yes)
  change (if XORSAT.solve b then
      if XORSAT.solve (joined b reports) then
        if reports.all Prod.snd then some true else none
      else some false else some false) = none
  rw [ite_eq_left ready,ite_eq_left result,ite_eq_right noFlag]

private theorem context_stays_undecided {f : CNF Nat} (width : f.IsExactThreeDistinct) (nonempty : f ≠ [])
    {b : Equations} (baseWords : ∀ a : Nat → Bool, b.Holds (canonical a)) :
    fromBase b (tables f) = none := by
  obtain ⟨c,used⟩ := List.exists_mem_of_ne_nil _ nonempty
  have present : triangleSite (clausePorts c) ∈ image f :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem used))
  obtain ⟨a,bad⟩ := some_uniform_word width used
  exact context_of_site_consequences_stays_undecided (encoded_bank_legal f)
    (image_has_site_consequences width) present bad baseWords

theorem image_stays_undecided {f : CNF Nat} (width : f.IsExactThreeDistinct) (nonempty : f ≠ []) :
    Join.solve (image f) = none :=
  context_stays_undecided width nonempty (common_base_keeps_every_source_word width)

theorem repeated_affine_rounds_stay_undecided {f : CNF Nat}
    (width : f.IsExactThreeDistinct) (nonempty : f ≠ []) (n : Nat) :
    fromBase ((fun b => joined b (refine b (tables f)))^[n] (commonBase (tables f))) (tables f) = none := by
  let next (b : Equations) := joined b (refine b (tables f))
  have invariant (i : Nat) (a : Nat → Bool) : (next^[i] (commonBase (tables f))).Holds (canonical a) := by
    induction i generalizing a with
    | zero => exact common_base_keeps_every_source_word width a
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact affine_round_preserves_source_words width ih a
  exact context_stays_undecided width nonempty (invariant n)

def positiveSample : CNF Nat := [[(0,true),(1,true),(2,true)]]

def negativeSample : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(2,false)],
    [(0,true),(1,false),(2,true)],[(0,true),(1,false),(2,false)]]

theorem matched_nae_images_stay_undecided :
    Represented (image positiveSample) ∧ ¬ Represented (image negativeSample) ∧
      Join.solve (image positiveSample) = none ∧ Join.solve (image negativeSample) = none := by
  have positiveWidth := (EUThreeSAT.syntaxCheck_iff positiveSample).mp (by decide)
  have negativeWidth := (EUThreeSAT.syntaxCheck_iff negativeSample).mp (by decide)
  have sat : positiveSample.NAESatisfiable := ⟨fun v => v == 0,by decide⟩
  have unsat : ¬ negativeSample.NAESatisfiable := by
    rintro ⟨a,fit⟩
    cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
      simp [negativeSample,CNF.evalNAE,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁,h₂] at fit
  exact ⟨(image_exact positiveWidth).mpr sat,fun yes => unsat ((image_exact negativeWidth).mp yes),
    image_stays_undecided positiveWidth (by decide),image_stays_undecided negativeWidth (by decide)⟩

theorem exists_opposite_undecided_banks :
    ∃ yes no : Bank, (Join.solve yes = none ∧ Represented yes) ∧
      (Join.solve no = none ∧ ¬ Represented no) := by
  obtain ⟨live,dead,yes,no⟩ := matched_nae_images_stay_undecided
  exact ⟨image positiveSample,image negativeSample,⟨yes,live⟩,⟨no,dead⟩⟩

#print axioms common_base_keeps_every_source_word
#print axioms affine_round_preserves_source_words
#print axioms image_stays_undecided
#print axioms repeated_affine_rounds_stay_undecided
#print axioms matched_nae_images_stay_undecided

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier
