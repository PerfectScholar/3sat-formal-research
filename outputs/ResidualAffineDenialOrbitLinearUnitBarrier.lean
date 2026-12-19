import ResidualAffineDenialOrbitProjectionLinearBarrier
import ResidualProbeNative

/-! On a linear ternary clause list, unit propagation determines where
affine pair closure can refute a conditioned instance. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin pin_exact)
open DistinctSupports (support support_mem)
open PeriodQuotient (Good)
open LinearTwoPinMinimum (withoutNames without_support)

set_option maxHeartbeats 850000

private theorem pin_holds (l : Literal Nat) (a : Assignment) :
    (pin l).Holds a ↔ a l.1 = l.2 :=
  (pin_exact l a).trans (Literal.eval_eq_true_iff a l)

private theorem pins_holds (ps : Clause Nat) (a : Assignment) :
    AffineSystem.Holds (ps.map pin) a ↔ ∀ l ∈ ps, a l.1 = l.2 := by
  simp only [AffineSystem.Holds,List.forall_mem_map,pin_holds]

private theorem pin_labels (ps : Clause Nat) :
    (XORSAT.labels (ps.map pin)).toFinset = (ps.map Prod.fst).toFinset := by
  ext v
  simp only [List.mem_toFinset,XORSAT.mem_labels]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    exact List.mem_map.mpr ⟨l,hl,(List.mem_singleton.mp hv).symm⟩
  · intro hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact ⟨pin l,List.mem_map_of_mem hl,by simp [pin]⟩

private theorem full_trail_distinct {f : CNF Nat} {ps : Clause Nat}
    (distinct : (ps.map Prod.fst).Nodup) :
    ((ps ++ (f.restrictList ps).unitTrail).map Prod.fst).Nodup := by
  rw [List.map_append,List.nodup_append]
  refine ⟨distinct,(f.restrictList ps).unitTrail_nodup_vars,?_⟩
  intro v onPin w onTrail same
  subst w
  obtain ⟨l,seen,rfl⟩ := List.mem_map.mp onTrail
  have live := (f.restrictList ps).mem_vars_of_mem_unitTrail seen
  exact (Finset.mem_sdiff.mp (f.vars_restrictList_subset ps (List.mem_toFinset.mpr live))).2
    (List.mem_toFinset.mpr onPin)

private theorem residual_eq (f : CNF Nat) (ps : Clause Nat) :
    (f.restrictList ps).unitPropagate =
      f.restrictList (ps ++ (f.restrictList ps).unitTrail) := by
  rw [CNF.unitPropagate_eq_restrictList]
  simp [CNF.restrictList,List.foldl_append]

private theorem surviving_filter_mem {f : CNF Nat} {r : Clause Nat} (seen : r ∈ f) (ps : Clause Nat)
    (none : ∀ l ∈ ps,l ∉ r) :
    withoutNames r (ps.map Prod.fst).toFinset ∈ f.restrictList ps := by
  induction ps generalizing f r with
  | nil => simpa [withoutNames] using seen
  | cons p ps ih =>
    let s := r.filter fun l => decide (l ≠ (p.1,!p.2))
    have no : p ∉ r := none p List.mem_cons_self
    have still : s ∈ f.restrict p.1 p.2 := CNF.mem_restrict.mpr
      ⟨r,seen,by simpa using no,rfl⟩
    have reduced := ih still (fun l hl hs => none l (List.mem_cons_of_mem _ hl) (List.mem_filter.mp hs).1)
    have eq : withoutNames s (ps.map Prod.fst).toFinset = withoutNames r ((p::ps).map Prod.fst).toFinset := by
      unfold withoutNames s
      rw [List.filter_filter]
      apply List.filter_congr
      intro l hl
      by_cases fixed : l.1 = p.1
      · have differ : l.2 ≠ p.2 := by
          intro same
          exact no ((Prod.ext fixed same) ▸ hl)
        have off : l = (p.1,!p.2) := Prod.ext fixed (Bool.eq_not_of_ne differ)
        simp [off]
      · have off : l ≠ (p.1,!p.2) := by
          intro eq
          have names := congrArg (fun x : Literal Nat => x.1) eq
          exact fixed names
        simp [fixed,off]
    exact eq ▸ reduced

private theorem width_of_survivor {f : CNF Nat} (shape : HornPair.LinearThree f) {ps : Clause Nat}
    (quiet : Probe.scan 0 (f.restrictList ps) = false) {r : Clause Nat} (seen : r ∈ f)
    (none : ∀ l ∈ ps ++ (f.restrictList ps).unitTrail,l ∉ r) :
    (support r ∩ ((ps ++ (f.restrictList ps).unitTrail).map Prod.fst).toFinset).card ≤ 1 := by
  let path := ps ++ (f.restrictList ps).unitTrail
  let d := withoutNames r (path.map Prod.fst).toFinset
  have stored := surviving_filter_mem seen path none
  have survives : d ∈ (f.restrictList ps).unitPropagate := (residual_eq f ps).symm ▸ stored
  have notZero : d.length ≠ 0 := by
    intro zero
    have nil : d = [] := List.length_eq_zero_iff.mp zero
    have empty := (Probe.emptyRow_iff _).mpr (nil ▸ survives)
    exact Bool.false_ne_true (quiet.symm.trans empty)
  have notOne := CNF.length_ne_one_of_mem_unitPropagate survives
  have size := LinearTwoPinMinimum.support_length_of_residual shape stored
  have count := Finset.card_sdiff_add_card_inter (support r) (path.map Prod.fst).toFinset
  rw [← without_support,size,(shape.1 r seen).2] at count
  change d.length + (support r ∩ (path.map Prod.fst).toFinset).card = 3 at count
  change (support r ∩ (path.map Prod.fst).toFinset).card ≤ 1
  omega

private theorem comparison_for_units {f : CNF Nat} (shape : HornPair.LinearThree f) {ps : Clause Nat}
    (quiet : Probe.scan 0 (f.restrictList ps) = false) :
    let path := ps ++ (f.restrictList ps).unitTrail
    ∀ c ∈ f, Vacuous (path.map pin) (coordinateBank c) ∨
      (support c ∩ (XORSAT.labels (path.map pin)).toFinset).card ≤ 1 := by
  intro path c used
  classical
  by_cases selected : ∃ l ∈ path, l ∈ c
  · obtain ⟨l,hl,hc⟩ := selected
    exact Or.inl fun a fit => (bank_clear c a).mpr ((Clause.eval_eq_true_iff ..).mpr
      ⟨l,hc,(pins_holds path a).mp fit l hl⟩)
  · refine Or.inr ?_
    rw [pin_labels]
    exact width_of_survivor shape quiet used (fun l hl hit => selected ⟨l,hl,hit⟩)

theorem raw_no_affine_conflict_of_unit_open {f : CNF Nat} (shape : HornPair.LinearThree f) {ps : Clause Nat}
    (distinct : (ps.map Prod.fst).Nodup) (quiet : Probe.scan 0 (f.restrictList ps) = false) :
    PairClosure.refutes (Feedback.bare (ps.map pin),OrderedOverlap.compileBanks (rawQuery f)) = false := by
  let path := ps ++ (f.restrictList ps).unitTrail
  let Q := path.map pin
  have live : XORSAT.Satisfiable Q :=
    ⟨CNF.applyAssignList path (fun _ => false),(pins_holds ..).mpr
       (fun _ hl => CNF.applyAssignList_eq_of_nodup (full_trail_distinct (f := f) distinct) _ hl)⟩
  have pair := pairs_transfer (raw_bank_matches f shape) (pair_span_of_overlap shape (comparison_for_units shape quiet))
  refine pair_cannot_refute live (raw_bank_good f) pair (fun a fit => ?_)
  change (CollectiveCover.conditioned (Feedback.bare (ps.map pin))).Holds a
  rw [PairHull.bare_conditioned]
  exact (pins_holds ..).mpr (fun l hl => (pins_holds ..).mp fit l (List.mem_append_left _ hl))

#print axioms raw_no_affine_conflict_of_unit_open

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.AffineComparison
