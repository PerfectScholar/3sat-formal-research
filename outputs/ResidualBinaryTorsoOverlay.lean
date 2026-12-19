import ResidualBinaryTorsoSharedSeeds

/-! A binary torso is shared across a batch of distinct overlays. Only the overlap
of variable supports is sent to the cached consequence table for each overlay. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.Overlay

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope
open BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_exact clauseCheck_poly)
open GuardedCoreProjection (Projects Agree)

set_option maxHeartbeats 1700000

abbrev Cache := GuardImplicationTable.Oracle × List Nat

def cache (f : CNF Nat) : Cache := (GuardImplicationTable.build f,f.distinctVars)

def boundary (p : Cache × CNF Nat) : List Nat := p.2.distinctVars.filter p.1.2.contains

theorem boundary_mem (f g : CNF Nat) (v : Nat) :
    v ∈ boundary (cache f,g) ↔ v ∈ g.vars ∧ v ∈ f.vars := by
  simp only [cache,boundary,List.mem_filter,List.contains_iff_mem,CNF.mem_distinctVars]

def summary (p : Cache × CNF Nat) : CNF Nat :=
  (BinaryCoreSummary.catalog (boundary p)).filter (clauseCheck p.1.1)

theorem summary_eq {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (g : CNF Nat) :
    summary (cache f,g) = GuardPrivate.summary f (boundary (cache f,g)) := by
  apply List.filter_congr
  intro r used
  have short := ((BinaryCoreSummary.catalog_spec _ _).mp used).1
  exact Bool.eq_iff_iff.mpr ((clauseCheck_exact width r short).trans (GuardPrivate.rejects_exact width r).symm)

theorem summary_length (p : Cache × CNF Nat) :
    (summary p).length ≤ 1 + 2 * (boundary p).length + 4 * (boundary p).length ^ 2 := by
  unfold summary
  rw [← BinaryCoreSummary.catalog_length]
  exact List.length_filter_le _ _

theorem summary_row {p : Cache × CNF Nat} {r : Clause Nat} (used : r ∈ summary p) :
    r.length ≤ 2 ∧ ∀ l ∈ r,l.1 ∈ boundary p :=
  (BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp used).1

theorem summary_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (g : CNF Nat) (a : Nat → Bool) :
    (summary (cache f,g)).eval a = true ↔ Projects f g.vars a := by
  rw [summary_eq width,GuardPrivate.summary_exact width (fun v h => ((boundary_mem f g v).mp h).2)]
  constructor
  · rintro ⟨w,model,agrees⟩
    let w' (v : Nat) := if v ∈ f.vars then w v else a v
    refine ⟨w',?_,?_⟩
    · rwa [CNF.eval_congr (fun v hv => show w' v = w v from ite_eq_left hv)]
    · intro v hv
      by_cases inBase : v ∈ f.vars
      · exact (ite_eq_left inBase).trans (agrees v ((boundary_mem f g v).mpr ⟨hv,inBase⟩))
      · exact ite_eq_right inBase
  · rintro ⟨w,model,agrees⟩
    exact ⟨w,model,fun v hv => agrees v ((boundary_mem f g v).mp hv).1⟩

def reduced (p : Cache × CNF Nat) : CNF Nat := summary p ++ p.2

theorem reduced_exact {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (g : CNF Nat) (a : Nat → Bool) :
    (reduced (cache f,g)).eval a = true ↔ Projects (f ++ g) g.vars a := by
  rw [reduced,CNF.eval_append,Bool.and_eq_true,summary_exact width]
  constructor
  · rintro ⟨⟨w,base,agrees⟩,overlay⟩
    refine ⟨w,?_,agrees⟩
    rw [CNF.eval_append,Bool.and_eq_true,CNF.eval_congr agrees]
    exact ⟨base,overlay⟩
  · rintro ⟨w,whole,agrees⟩
    rw [CNF.eval_append,Bool.and_eq_true] at whole
    exact ⟨⟨w,whole.1,agrees⟩,(CNF.eval_congr agrees).symm ▸ whole.2⟩

theorem reduced_sat {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 2) (g : CNF Nat) :
    (reduced (cache f,g)).Satisfiable ↔ (f ++ g).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨w,yes,_⟩ := (reduced_exact width g a).mp model
    exact ⟨w,yes⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(reduced_exact width g a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem reduced_width {p : Cache × CNF Nat} (width : ∀ r ∈ p.2,r.length ≤ 2) :
    ∀ r ∈ reduced p,r.length ≤ 2 := by
  intro r used
  rcases List.mem_append.mp used with first | latter
  · exact (summary_row first).1
  · exact width r latter

def solve (p : Cache × CNF Nat) : Bool := TwoSAT.solve (reduced p)

theorem solve_exact {f g : CNF Nat} (base : ∀ r ∈ f,r.length ≤ 2) (added : ∀ r ∈ g,r.length ≤ 2) :
    solve (cache f,g) = true ↔ (f ++ g).Satisfiable :=
  ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right (reduced_width added))).trans (reduced_sat base g)

def solveBatch (p : CNF Nat × List (CNF Nat)) : List Bool :=
  let data := cache p.1
  p.2.map fun g => solve (data,g)

theorem solve_batch_exact {f : CNF Nat} (base : ∀ r ∈ f,r.length ≤ 2) (gs : List (CNF Nat))
    (added : ∀ g ∈ gs,∀ r ∈ g,r.length ≤ 2) :
    solveBatch (f,gs) = gs.map (fun g => TwoSAT.solve (f ++ g)) := by
  apply List.map_congr_left
  intro g used
  have width : ∀ r ∈ f ++ g,r.length ≤ 2 := by
    intro r found
    exact (List.mem_append.mp found).elim (base r) (added g used r)
  exact Bool.eq_iff_iff.mpr ((solve_exact base (added g used)).trans
    ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right width)).symm)

private abbrev C := encCNF
private abbrev Q := GuardImplicationTable.encOracle
private abbrev V := encList encNat
private abbrev R := BatchBinary.encRow
private abbrev K := encPair Q V
private abbrev A := encPair K C
private abbrev G := encList C

theorem cache_poly : ComputableInPolyTime cache C K :=
  GuardImplicationTable.build_poly.prod (CNF.computableInPolyTime_distinctVars encNat)

theorem boundary_poly : ComputableInPolyTime boundary A V :=
  filterWithInput (test := fun (p : Cache × CNF Nat) v => p.1.2.contains v)
    ((CNF.computableInPolyTime_distinctVars encNat).comp (snd K C))
    (contains (fst A encNat).fst'.snd' (snd A encNat))

theorem summary_poly : ComputableInPolyTime summary A C := by
  let data := fst A R
  exact filterWithInput (test := fun (p : Cache × CNF Nat) r => clauseCheck p.1.1 r)
    (GuardPrivate.catalog_poly.comp boundary_poly)
    (clauseCheck_poly.comp (data.fst'.fst'.prod (snd A R)))

theorem reduced_poly : ComputableInPolyTime reduced A C :=
  listAppend' summary_poly (snd K C)

theorem solve_poly : ComputableInPolyTime solve A encBool :=
  TwoSAT.computableInPolyTime_solve.comp reduced_poly

theorem solve_batch_poly : ComputableInPolyTime solveBatch (encPair C G) (encList encBool) := by
  let B := encPair K G
  have mapQueries := mapWithInput (f := fun (p : Cache × List (CNF Nat)) g => solve (p.1,g))
    (snd K G) (solve_poly.comp ((fst B C).fst'.prod (snd B C)))
  exact (mapQueries.comp ((cache_poly.comp (fst C G)).prod (snd C G))).of_enc_eq (fun _ => rfl)

private def commonChain : CNF Nat := [[(0,false),(1,true)],[(1,false),(2,true)]]

private def incompatibleOverlay : CNF Nat := [[(0,true)],[(2,false)],[(4,true)]]

private def compatibleOverlay : CNF Nat := [[(0,true)],[(2,true)],[(4,true)]]

theorem hidden_intermediate_changes_answer :
    boundary (cache commonChain,incompatibleOverlay) = [0,2] ∧
    boundary (cache commonChain,compatibleOverlay) = [0,2] ∧
    solveBatch (commonChain,[incompatibleOverlay,compatibleOverlay]) = [false,true] := by decide +kernel

theorem empty_boundary_preserves_inconsistent_torso :
    let dead : CNF Nat := [[(0,true)],[(0,false)]]
    let outside : CNF Nat := [[(1,true)]]
    boundary (cache dead,outside) = [] ∧ summary (cache dead,outside) = [[]] ∧
    solve (cache dead,outside) = false := by decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.Overlay
