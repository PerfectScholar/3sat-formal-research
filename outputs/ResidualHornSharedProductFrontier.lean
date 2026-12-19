import ResidualHornSharedProductBranchReplayNative
import ResidualAffineLocalBinaryInterfaceNative

/-! Eliminate private coordinates of both representations before building a moment system. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Frontier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open SharedJoinHardness (Frames Joint)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
  (boundaryCNF visiblePorts boundary_exact boundary_width boundary_length)

set_option maxHeartbeats 2700000
set_option maxRecDepth 19000

def absorb (p : Frames) : Frames := (AffineAbsorption.retain (p.2,p.1),p.2)

theorem absorb_exact (p : Frames) : Joint (absorb p) ↔ Joint p := by
  constructor
  · rintro ⟨a,h,g⟩
    exact ⟨a,(AffineAbsorption.retain_exact (p.2,p.1) a g).mp h,g⟩
  · rintro ⟨a,h,g⟩
    exact ⟨a,(AffineAbsorption.retain_exact (p.2,p.1) a g).mpr h,g⟩

theorem absorb_vars (p : Frames) : (absorb p).1.vars ⊆ p.1.vars := by
  intro v hv
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp hv
  exact CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp hr).1,b,hl⟩

theorem absorb_thin {p : Frames} (thin : Thin p.1) : Thin (absorb p).1 :=
  fun r hr => thin r (List.mem_filter.mp hr).1

def affineExterior (p : Frames) : Names := (XORSAT.labels p.2).filter fun v => !p.1.vars.contains v

theorem affineExterior_mem (p : Frames) (v : Nat) : v ∈ affineExterior p ↔
    v ∈ XORSAT.labels p.2 ∧ v ∉ p.1.vars := by simp [affineExterior]

def forgetAffine (p : Frames) : Frames := (p.1,AffineRows.project p.2 (affineExterior p))

theorem forget_affine_exact (p : Frames) : Joint (forgetAffine p) ↔ Joint p := by
  constructor
  · rintro ⟨a,h,g⟩
    obtain ⟨w,agrees,on⟩ := (AffineRows.project_exact ..).mp g
    have matchBinary := CNF.eval_congr (fun v hv => agrees v (fun off => ((affineExterior_mem p v).mp off).2 hv))
    exact ⟨w,matchBinary.trans h,on⟩
  · rintro ⟨a,h,g⟩
    exact ⟨a,h,(AffineRows.project_exact ..).mpr ⟨a,fun _ _ => rfl,g⟩⟩

theorem forget_affine_scope (p : Frames) {v : Nat} (used : v ∈ XORSAT.labels (forgetAffine p).2) :
    v ∈ XORSAT.labels p.2 ∧ v ∈ p.1.vars := by
  obtain ⟨r,hr,hv⟩ := XORSAT.mem_labels.mp used
  have original := (AffineRows.project_board p.2 (affineExterior p) r hr).subset hv
  refine ⟨original,?_⟩
  by_contra absent
  exact AffineRows.project_omits p.2 (affineExterior p) ((affineExterior_mem ..).mpr ⟨original,absent⟩) r hr hv

def forgetBinary (p : Frames) : Frames := (boundaryCNF p.1 (XORSAT.labels p.2),p.2)

theorem forget_binary_exact {p : Frames} (thin : Thin p.1) : Joint (forgetBinary p) ↔ Joint p := by
  constructor
  · rintro ⟨a,h,g⟩
    obtain ⟨w,h',agrees⟩ := (boundary_exact thin ..).mp h
    refine ⟨w,h',fun e he => ?_⟩
    unfold AffineEquation.Holds
    rw [List.map_congr_left (fun v hv => agrees v (XORSAT.mem_labels.mpr ⟨e,he,hv⟩))]
    exact g e he
  · rintro ⟨a,h,g⟩
    exact ⟨a,(boundary_exact thin ..).mpr ⟨a,h,fun _ _ => rfl⟩,g⟩

theorem forget_binary_scope (p : Frames) {v : Nat} (used : v ∈ (forgetBinary p).1.vars) :
    v ∈ XORSAT.labels p.2 ∧ v ∈ p.1.vars := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
  have inPorts := ((BinaryCoreSummary.catalog_spec _ _).mp (List.mem_filter.mp hr).1).2 _ hl
  have x := List.mem_filter.mp inPorts
  exact ⟨x.1,List.contains_iff_mem.mp x.2⟩

def candidate (p : Frames) : Frames := absorb (forgetBinary (forgetAffine (absorb p)))

theorem candidate_exact {p : Frames} (thin : Thin p.1) : Joint (candidate p) ↔ Joint p :=
  (absorb_exact _).trans ((forget_binary_exact (p := forgetAffine (absorb p)) (absorb_thin thin)).trans
    ((forget_affine_exact _).trans (absorb_exact p)))

theorem candidate_thin (p : Frames) : Thin (candidate p).1 :=
  absorb_thin (fun r hr => boundary_width _ _ r hr)

theorem candidate_binary_scope (p : Frames) {v : Nat} (used : v ∈ (candidate p).1.vars) :
    v ∈ XORSAT.labels (candidate p).2 ∧ v ∈ p.1.vars := by
  have h := forget_binary_scope _ (absorb_vars _ used)
  exact ⟨h.1,absorb_vars _ h.2⟩

theorem candidate_affine_scope (p : Frames) {v : Nat} (used : v ∈ XORSAT.labels (candidate p).2) :
    v ∈ XORSAT.labels p.2 ∧ v ∈ p.1.vars := by
  have h := forget_affine_scope (absorb p) used
  exact ⟨h.1,absorb_vars _ h.2⟩

theorem candidate_affine_length (p : Frames) : (candidate p).2.length ≤ p.2.length :=
  AffineRows.project_length ..

theorem candidate_binary_length (p : Frames) :
    (candidate p).1.length ≤ 1 + 2 * (XORSAT.labels (candidate p).2).length +
      4 * (XORSAT.labels (candidate p).2).length ^ 2 :=
  (List.length_filter_le ..).trans (boundary_length ..)

def size (p : Frames) : Nat := p.1.distinctVars.length + (XORSAT.labels p.2).length

theorem size_card (p : Frames) : size p = p.1.vars.toFinset.card + (XORSAT.labels p.2).toFinset.card := by
  have same : p.1.distinctVars.toFinset = p.1.vars.toFinset := by
    ext v
    simp only [List.mem_toFinset,CNF.mem_distinctVars]
  rw [size,← List.toFinset_card_of_nodup (CNF.nodup_distinctVars p.1),same,
    List.toFinset_card_of_nodup (XORSAT.nodup_labels p.2)]

def step (p : Frames) : Frames :=
  let q := candidate p
  if size q < size p then q else p

theorem step_exact {p : Frames} (thin : Thin p.1) : Joint (step p) ↔ Joint p := by
  by_cases small : size (candidate p) < size p <;> simp [step,small,candidate_exact thin]

theorem step_thin {p : Frames} (thin : Thin p.1) : Thin (step p).1 := by
  by_cases small : size (candidate p) < size p <;> simp [step,small,candidate_thin,thin]

theorem step_binary_scope (p : Frames) : (step p).1.vars ⊆ p.1.vars := by
  intro v used
  by_cases small : size (candidate p) < size p
  · exact (candidate_binary_scope p (by simpa [step,small] using used)).2
  · simpa [step,small] using used

theorem step_affine_scope (p : Frames) : XORSAT.labels (step p).2 ⊆ XORSAT.labels p.2 := by
  intro v used
  by_cases small : size (candidate p) < size p
  · exact (candidate_affine_scope p (by simpa [step,small] using used)).1
  · simpa [step,small] using used

theorem step_affine_length (p : Frames) : (step p).2.length ≤ p.2.length := by
  by_cases small : size (candidate p) < size p <;> simp [step,small,candidate_affine_length]

theorem step_fixed_support {p : Frames} (fixed : step p = p) (v : Nat) :
    v ∈ p.1.vars ↔ v ∈ XORSAT.labels p.2 := by
  have no : ¬size (candidate p) < size p := by
    intro small
    have same : candidate p = p := by simpa [step,small] using fixed
    simp [same] at small
  let q := candidate p
  have bin (w : Nat) (h : w ∈ q.1.vars.toFinset) : w ∈ p.1.vars.toFinset :=
    List.mem_toFinset.mpr (candidate_binary_scope p (List.mem_toFinset.mp h)).2
  have aff (w : Nat) (h : w ∈ (XORSAT.labels q.2).toFinset) : w ∈ (XORSAT.labels p.2).toFinset :=
    List.mem_toFinset.mpr (candidate_affine_scope p (List.mem_toFinset.mp h)).1
  have counts := Nat.le_of_not_gt no
  rw [size_card,size_card] at counts
  have first : q.1.vars.toFinset = p.1.vars.toFinset := by
    apply Finset.eq_of_subset_of_card_le bin
    have c := Finset.card_le_card aff
    change p.1.vars.toFinset.card + (XORSAT.labels p.2).toFinset.card ≤
      q.1.vars.toFinset.card + (XORSAT.labels q.2).toFinset.card at counts
    omega
  have second : (XORSAT.labels q.2).toFinset = (XORSAT.labels p.2).toFinset := by
    apply Finset.eq_of_subset_of_card_le aff
    have c := Finset.card_le_card bin
    change p.1.vars.toFinset.card + (XORSAT.labels p.2).toFinset.card ≤
      q.1.vars.toFinset.card + (XORSAT.labels q.2).toFinset.card at counts
    omega
  constructor
  · intro h
    have found : v ∈ q.1.vars := List.mem_toFinset.mp (first.symm ▸ List.mem_toFinset.mpr h)
    exact (candidate_affine_scope p (candidate_binary_scope p found).1).1
  · intro h
    have found : v ∈ XORSAT.labels q.2 := List.mem_toFinset.mp (second.symm ▸ List.mem_toFinset.mpr h)
    exact (candidate_affine_scope p found).2

theorem iterate_fixed (p : Frames) (n : Nat) (enough : size p ≤ n) : step ((step^[n]) p) = (step^[n]) p := by
  induction n generalizing p with
  | zero =>
    have no : ¬ size (candidate p) < size p := by omega
    simp [step,no]
  | succ n ih =>
    by_cases small : size (candidate p) < size p
    · have less : size (step p) ≤ n := by simp only [step,small,ite_true]; omega
      rw [Function.iterate_succ_apply]
      exact ih (step p) less
    · have fixed : step p = p := by simp [step,small]
      rw [Function.iterate_fixed fixed, fixed]

def reduce (p : Frames) : Frames := (step^[size p]) p

theorem reduce_fixed (p : Frames) : step (reduce p) = reduce p := iterate_fixed p _ le_rfl

theorem reduce_support (p : Frames) (v : Nat) : v ∈ (reduce p).1.vars ↔ v ∈ XORSAT.labels (reduce p).2 :=
  step_fixed_support (reduce_fixed p) v

theorem iterate_exact {p : Frames} (thin : Thin p.1) (n : Nat) :
    Thin ((step^[n]) p).1 ∧ (Joint ((step^[n]) p) ↔ Joint p) := by
  induction n with
  | zero => exact ⟨thin,Iff.rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨step_thin ih.1,(step_exact ih.1).trans ih.2⟩

theorem reduce_exact {p : Frames} (thin : Thin p.1) : Joint (reduce p) ↔ Joint p := (iterate_exact thin _).2

theorem reduce_binary_scope (p : Frames) : (reduce p).1.vars ⊆ p.1.vars := by
  have loop (n : Nat) : ((step^[n]) p).1.vars ⊆ p.1.vars := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => rw [Function.iterate_succ_apply']; exact fun _ h => ih (step_binary_scope _ h)
  exact loop _

theorem reduce_affine_scope (p : Frames) : XORSAT.labels (reduce p).2 ⊆ XORSAT.labels p.2 := by
  have loop (n : Nat) : XORSAT.labels ((step^[n]) p).2 ⊆ XORSAT.labels p.2 := by
    induction n with
    | zero => exact fun _ h => h
    | succ n ih => rw [Function.iterate_succ_apply']; exact fun _ h => ih (step_affine_scope _ h)
  exact loop _

theorem reduced_coordinate_scope (p : Frames) {v : Nat} (used : v ∈ coordinateNames (reduce p)) :
    v ∈ p.1.vars ∧ v ∈ XORSAT.labels p.2 := by
  have side := List.mem_append.mp (List.mem_dedup.mp used)
  have left := side.elim id ((reduce_support p v).mpr)
  exact ⟨reduce_binary_scope p left,reduce_affine_scope p ((reduce_support p v).mp left)⟩

theorem reduce_zero_of_disjoint {p : Frames} (apart : ∀ v ∈ p.1.vars,v ∉ XORSAT.labels p.2) :
    size (reduce p) = 0 := by
  have binary : (reduce p).1.vars = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v used
    exact apart v (reduce_binary_scope p used) (reduce_affine_scope p ((reduce_support p v).mp used))
  have affine : XORSAT.labels (reduce p).2 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v used
    exact apart v (reduce_binary_scope p ((reduce_support p v).mpr used)) (reduce_affine_scope p used)
  simp [size_card,binary,affine]

def decideCore (p : Frames) : Option Bool :=
  if size p = 0 then some (p.1.eval (fun _ => false) && XORSAT.solve p.2) else BranchReplay.solve p

theorem zero_core_exact {p : Frames} (empty : size p = 0) :
    (p.1.eval (fun _ => false) && XORSAT.solve p.2) = true ↔ Joint p := by
  have no : p.1.vars = [] := by
    rw [size_card] at empty
    have noCount : p.1.vars.toFinset.card = 0 := by omega
    have noVars := Finset.card_eq_zero.mp noCount
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro v used
    have hit := List.mem_toFinset.mpr used
    rw [noVars] at hit
    exact Finset.notMem_empty _ hit
  have agrees (a : Assignment) : p.1.eval a = p.1.eval (fun _ => false) :=
    CNF.eval_congr (fun v hv => (List.not_mem_nil (no ▸ hv)).elim)
  rw [Bool.and_eq_true,XORSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨yes,a,on⟩
    exact ⟨a,(agrees a).trans yes,on⟩
  · rintro ⟨a,h,g⟩
    exact ⟨(agrees a).symm.trans h,a,g⟩

theorem decide_core_exact {p : Frames} {b : Bool} (got : decideCore p = some b) : b = true ↔ Joint p := by
  by_cases empty : size p = 0
  · have value : (p.1.eval (fun _ => false) && XORSAT.solve p.2) = b := by
      simpa only [decideCore,empty,ite_true,Option.some.injEq] using got
    have correct := zero_core_exact empty
    rwa [value] at correct
  · exact BranchReplay.solve_exact (by simpa [decideCore,empty] using got)

def tryReduced (p : Frames) : Option Bool :=
  if p.1.all binaryCheck then decideCore (reduce p) else none

def solve (p : Frames) : Option Bool := (tryReduced p).orElse fun _ => BranchReplay.solve p

theorem try_reduced_exact {p : Frames} {b : Bool} (got : tryReduced p = some b) : b = true ↔ Joint p := by
  by_cases allowed : p.1.all binaryCheck = true
  · have thin : Thin p.1 := fun r hr => of_decide_eq_true (List.all_eq_true.mp allowed r hr)
    have hit : decideCore (reduce p) = some b := by simpa [tryReduced,allowed] using got
    exact (decide_core_exact hit).trans (reduce_exact thin)
  · simp [tryReduced,allowed] at got

theorem solve_exact {p : Frames} {b : Bool} (got : solve p = some b) : b = true ↔ Joint p := by
  cases first : tryReduced p with
  | none => exact BranchReplay.solve_exact (by simpa [solve,first] using got)
  | some v =>
    have equal : v = b := by simpa [solve,first] using got
    subst b
    exact try_reduced_exact first

theorem solve_extends {p : Frames} {b : Bool} (prior : BranchReplay.solve p = some b) : solve p = some b := by
  cases first : tryReduced p with
  | none => simp [solve,first,prior]
  | some v =>
    have same := (try_reduced_exact first).trans (BranchReplay.solve_exact prior).symm
    have equal : v = b := by cases v <;> cases b <;> simp_all
    simp [solve,first,equal]

theorem solve_disjoint {p : Frames} (thin : Thin p.1)
    (apart : ∀ v ∈ p.1.vars,v ∉ XORSAT.labels p.2) : ∃ b,solve p = some b := by
  have allowed : p.1.all binaryCheck = true := List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
  exact ⟨(reduce p).1.eval (fun _ => false) && XORSAT.solve (reduce p).2,
    by simp [solve,tryReduced,allowed,decideCore,reduce_zero_of_disjoint apart]⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Frontier
