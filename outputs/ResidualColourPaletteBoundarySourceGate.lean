import ResidualColourPaletteBoundaryCompactEntry
import ResidualBinaryTorsoCenterSubsumingCoverage

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SourceGate

open Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Complexity hiding Graph
open CompactGeometry (clausePiece clause_piece_free clause_piece_live compact_triangle compact_capacity
  compact_piece_has_owner)
open PalettePaths (AdjacencyImage)
open CrownSideRepair (boundary)
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)

open CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation.Subsuming
  (shorten shorten_eval shorten_poly shorten_width linear_shorten)

private abbrev Row := encList (encPair encNat encBool)
private abbrev Verdict := encOption encBool

set_option maxRecDepth 6000
set_option maxHeartbeats 850000

private theorem port_list_nodup {f : CNF Nat} {c : Clause Nat} (hc : c ∈ f) :
    (c.dedup.map (SAT.literalVertex f)).Nodup := by
  apply (List.nodup_map_iff_inj_on (List.nodup_dedup _)).mpr
  rintro ⟨x,a⟩ h ⟨y,b⟩ _ hit
  have used : x ∈ f.vars := CNF.mem_vars.mpr ⟨c,hc,a,List.mem_dedup.mp h⟩
  simp only [SAT.literalVertex,Nat.pair_eq_pair,true_and] at hit
  have same : x = y := (List.idxOf_inj used).mp hit.1
  have sign : a = b := by cases a <;> cases b <;> simp_all
  simp [same,sign]

private theorem mem_dedup_ports (f : CNF Nat) (c : Clause Nat) (v : Nat) :
    v ∈ c.dedup.map (SAT.literalVertex f) ↔ v ∈ c.map (SAT.literalVertex f) := by
  simp only [List.mem_map,List.mem_dedup]

theorem exact_free_count {f : CNF Nat} {c : Clause Nat} {i : Nat} (hc : (c,i) ∈ f.zipIdx)
    (nonempty : 0 < c.length) :
    (free (compactInput f) (boundary (compactAttack f) (clausePiece f i))).length = c.dedup.length := by
  have actual : c ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc)
  let front := free (compactInput f) (boundary (compactAttack f) (clausePiece f i))
  let ports := c.dedup.map (SAT.literalVertex f)
  have same (v : Nat) : v ∈ front ↔ v ∈ ports :=
    (clause_piece_free hc nonempty v).trans (mem_dedup_ports f c v).symm
  have frontUnique : front.Nodup := (List.nodup_dedup _).filter _
  change front.length = c.dedup.length
  rw [← show ports.length = c.dedup.length from List.length_map _]
  exact Nat.le_antisymm (frontUnique.length_le_of_subset (fun _ h => (same _).mp h))
    ((port_list_nodup actual).length_le_of_subset (fun _ h => (same _).mpr h))

theorem canonical_caps_iff {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) (k : Nat) :
    (∀ r ∈ pieces (compactInput f),capacity 8 k (compactInput f) r = true) ↔
      ∀ c ∈ f,c.dedup.length ≤ k := by
  refine ⟨?_,?_⟩
  · intro caps c hc
    cases c with
    | nil => simp
    | cons l tail =>
      obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hc
      have tag : (l :: tail,i) ∈ f.zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (by simp [hi,eq])
      have live : 0 < (l :: tail).length := by simp
      have accepted := caps _ (clause_piece_live tag live)
      have bound : (free (compactInput f) (boundary (compactAttack f) (clausePiece f i))).length ≤ k :=
        of_decide_eq_true (Bool.and_eq_true_iff.mp accepted).2
      rw [exact_free_count tag live] at bound
      exact bound
  · intro caps r hr
    obtain ⟨c,i,hc,_,_,incl⟩ := compact_piece_has_owner hr
    have actual : c ∈ f := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hc)
    have unique : (free (compactInput f) (boundary (compactAttack f) r)).Nodup :=
      (List.nodup_dedup _).filter _
    have size := unique.length_le_of_subset (show free (compactInput f) (boundary (compactAttack f) r) ⊆
      c.dedup.map (SAT.literalVertex f) from fun _ hit => (mem_dedup_ports _ _ _).mpr (incl hit))
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (compact_capacity width hr)).1,
      decide_eq_true ((size.trans_eq (List.length_map _)).trans (caps c actual))⟩

private theorem caps_image_iff {p : Input} {h : Graph} {code : Nat → Nat}
    (im : AdjacencyImage p.1 h code) (tri : Triangle p) (m k : Nat) :
    (∀ r ∈ pieces (moved p h code),capacity m k (moved p h code) r = true) ↔
      ∀ r ∈ pieces p,capacity m k p r = true := by
  refine ⟨?_,?_⟩
  · intro fits r hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    have movedLive := (inner_image im tri).lower hx
    exact (capacity_image im tri m k x).symm.trans (fits _ (component_is_piece movedLive))
  · intro fits r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hr)
    obtain ⟨x,hx,rfl⟩ := (inner_image im tri y).mp hy
    exact (capacity_image im tri m k x).trans (fits _ (component_is_piece hx))

def clean (f : CNF Nat) : CNF Nat := f.map List.dedup

theorem clean_eval (f : CNF Nat) (a : Nat → Bool) : (clean f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp [clean,Clause.eval_eq_true_iff]

theorem clean_poly : ComputableInPolyTime clean encCNF encCNF :=
  ComputableInPolyTime.map (AutarkyProfile.dedup_poly (encPair encNat encBool))

theorem source_test_exact {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    {h : Graph} {code : Nat → Nat} (im : AdjacencyImage (compactInput f).1 h code) :
    binaryFormula (clean f) = true ↔ ∃ s,compile 8 2 (moved (compactInput f) h code) = some s := by
  have tri := compact_triangle f
  have graphTri := triangle_test_exact.mpr (triangle_image im tri)
  let p := moved (compactInput f) h code
  have screen : binaryFormula (clean f) = true ↔ ∀ r ∈ pieces p,capacity 8 2 p r = true := by
    rw [caps_image_iff im tri 8 2,canonical_caps_iff width 2]
    simp [binaryFormula,clean]
  rw [screen]
  change (∀ r ∈ pieces p,capacity 8 2 p r = true) ↔ ∃ s,compile 8 2 p = some s
  constructor
  · intro fits
    have check : graphTriangle p = true := graphTri
    exact ⟨compiled 8 2 p,by simp [compile,check,List.all_eq_true.mpr fits]⟩
  · rintro ⟨s,hit⟩
    have check : graphTriangle p = true := graphTri
    simp only [compile,check,Bool.true_and] at hit
    split at hit
    next fits => exact List.all_eq_true.mp fits
    next => contradiction

def reduced (f : CNF Nat) : CNF Nat := clean (shorten f)

theorem reduced_eval (f : CNF Nat) (a : Nat → Bool) : (reduced f).eval a = f.eval a := by
  rw [reduced,clean_eval,shorten_eval]

theorem reduced_poly : ComputableInPolyTime reduced encCNF encCNF :=
  clean_poly.comp shorten_poly

theorem reduced_width {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    ∀ c ∈ shorten f,c.length ≤ 3 := shorten_width width

def fast (f : CNF Nat) : Option Bool :=
  let g := reduced f
  if binaryFormula g then solveSummary g else none

theorem fast_total_iff (f : CNF Nat) : (∃ b,fast f = some b) ↔ binaryFormula (reduced f) = true := by
  cases ready : binaryFormula (reduced f) <;> simp [fast,solveSummary,ready]

theorem fast_total_iff_transported_cap {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3)
    {h : Graph} {code : Nat → Nat} (im : AdjacencyImage (compactInput (shorten f)).1 h code) :
    (∃ b,fast f = some b) ↔ ∃ s,compile 8 2 (moved (compactInput (shorten f)) h code) = some s :=
  (fast_total_iff f).trans (source_test_exact (reduced_width width) im)

attribute [local irreducible] CrownSideRegularize.observedInput PalettePaths.condenseRegularized in
theorem fast_total_iff_recovered_cap {f : CNF Nat} (width : ∀ c ∈ f,c.length ≤ 3) :
    (∃ b,fast f = some b) ↔
      ∃ h code s,PalettePaths.condenseRegularized (CrownSideRegularize.observedInput (shorten f)).1 = some h ∧
        AdjacencyImage (compactInput (shorten f)).1 h code ∧
        compile 8 2 (moved (compactInput (shorten f)) h code) = some s := by
  constructor
  · intro solved
    obtain ⟨h,code,found,img⟩ := observed_recovered_compact_image (shorten f)
    obtain ⟨s,built⟩ := (fast_total_iff_transported_cap width img).mp solved
    exact ⟨h,code,s,found,img,built⟩
  · rintro ⟨h,code,s,_,img,built⟩
    exact (fast_total_iff_transported_cap width img).mpr ⟨s,built⟩

theorem fast_exact {f : CNF Nat} {b : Bool} (hit : fast f = some b) : b = true ↔ f.Satisfiable := by
  have ready := (fast_total_iff f).mp ⟨b,hit⟩
  have found : solveSummary (reduced f) = some b := by simpa [fast,ready] using hit
  have equiv : (reduced f).Satisfiable ↔ f.Satisfiable := by
    simp only [CNF.Satisfiable,reduced_eval]
  exact (solve_summary_exact found).trans equiv

private theorem binary_formula_poly : ComputableInPolyTime binaryFormula encCNF encBool := by
  let small := binary_le' (length_list_binary' (id' (encIn := Row))) (const 2)
  exact allWithInput (test := fun (_ : CNF Nat) c => decide (c.length ≤ 2)) id'
    (small.comp (snd encCNF Row))

theorem fast_poly : ComputableInPolyTime fast encCNF Verdict :=
  (binary_formula_poly.ite solve_summary_poly (const (encOut := Verdict) none)).comp reduced_poly

theorem fast_declines_nonempty_linear {f : CNF Nat} (linear : HornPair.LinearThree f) (nonempty : f ≠ []) :
    fast f = none := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ nonempty
  have ⟨width,distinct⟩ := linear.1 c hc
  have uniqueNames : (c.map Prod.fst).Nodup := by
    change ((c.map Prod.fst : List Nat) : Multiset Nat).Nodup
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    simpa [DistinctSupports.support,width] using distinct
  have unique : c.Nodup := List.Nodup.of_map Prod.fst uniqueNames
  have kept : c ∈ reduced f := by
    rw [reduced,linear_shorten linear,clean]
    exact List.mem_map.mpr ⟨c,List.mem_dedup.mpr hc,unique.dedup⟩
  cases h : fast f with
  | none => rfl
  | some b =>
    have yes := (fast_total_iff f).mp ⟨b,h⟩
    have size : c.length ≤ 2 := of_decide_eq_true (List.all_eq_true.mp yes c kept)
    omega

def fallback (f : CNF Nat) : Option Bool := (observedSummary f).bind solveSummary

theorem fallback_exact {f : CNF Nat} {b : Bool} (hit : fallback f = some b) :
    b = true ↔ f.Satisfiable := by
  cases found : observedSummary f with
  | none => simp [fallback,found] at hit
  | some s =>
    have answer : solveSummary s = some b := by simpa [fallback,found] using hit
    exact (solve_summary_exact answer).trans (observed_summary_exact found)

def solve (f : CNF Nat) : Option Bool := (fast f).orElse fun _ => fallback f

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable := by
  cases front : fast f with
  | some c => exact fast_exact (by simpa [solve,front] using hit)
  | none => exact fallback_exact (by simpa [solve,front] using hit)

theorem solve_retains {f : CNF Nat} {b : Bool} (old : fallback f = some b) :
    solve f = some b := by
  cases front : fast f with
  | none => simpa [solve,front] using old
  | some a =>
    have same : a = b := Bool.eq_iff_iff.mpr ((fast_exact front).trans (fallback_exact old).symm)
    simp [solve,front,same]

attribute [local irreducible] ComputableInPolyTime encPair encOption observedSummary solveSummary fast in
theorem solve_poly : ComputableInPolyTime solve encCNF Verdict := by
  have rest : ComputableInPolyTime fallback encCNF Verdict :=
    (optionElimWithInput (body := fun (_ : CNF Nat) s => solveSummary s) observed_summary_poly
      (const (encOut := Verdict) none) (solve_summary_poly.comp (snd encCNF encCNF))).of_enc_eq
        (fun f => by cases found : observedSummary f <;> simp [fallback,found])
  exact (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) fast_poly rest
    ((optionSome encBool).comp (snd encCNF encBool))).of_enc_eq (fun f => by
      cases front : fast f <;> simp [solve,front])

def paired (flip : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(2,flip),(1,true)]]

theorem paired_merges : reduced (paired false) = [[(0,true),(1,true)]] := by decide +kernel
theorem paired_fast : fast (paired false) = some true := by decide +kernel
theorem paired_rejects_with_units : fast (paired false ++ [[(0,false)],[(1,false)]]) = some false := by
  decide +kernel
theorem same_sign_waits : fast (paired true) = none := by decide +kernel

end CanonicalResidual.ColourApexFold.PaletteBoundary.SourceGate
