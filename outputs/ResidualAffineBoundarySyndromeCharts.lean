import ResidualAffineBoundarySyndromeRepairNative
import ResidualAffinePhaseMaskSignedCoverNative

/-! Read unions of affine denials through three coordinates of a single observed clause. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (Satisfiable deny deny_exact)
open AffineRelativeBasis (holds_append)
open AffineTriangularPivots (Homogeneous cold cold_exact zero_model xor_board)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope scopeAt row row_fails
  tabulate bit bit_tabulate shift permits permits_iff normals local_annihilator equation equation_exact)

local notation "translate" => FlipNormalization.xor
local notation "observe" => BinaryTorsoPath.TwoCut.ScopedFlips.restrict

abbrev Observation := BinaryTorsoPath.TwoCut.ScopedFlips.Word
abbrev ObservationTable := BinaryTorsoPath.TwoCut.ScopedFlips.Table

set_option maxHeartbeats 1400000

def reads (s : Scope) : List Nat := [s.1,s.2.1,s.2.2]

def rowNames (c : Clause Nat) : List Nat := c.map Prod.fst

def determines (F : Equations) (s : Scope) (c : Clause Nat) : Bool :=
  SignedCoverStream.implies (Adaptive.Orbit.kernel F ++ cold (reads s),cold (rowNames c))

private theorem zero_reads {s : Scope} {d : Assignment} :
    (cold (reads s)).Holds d ↔ observe s d = (false,false,false) := by
  simp [cold_exact,AffineTriangularPivots.sameAt,reads,BinaryTorsoPath.TwoCut.ScopedFlips.restrict]

theorem determines_exact (F : Equations) (s : Scope) (c : Clause Nat) :
    determines F s c = true ↔ ∀ d : Assignment, (Adaptive.Orbit.kernel F).Holds d →
      observe s d = (false,false,false) → ∀ v ∈ rowNames c, d v = false := by
  rw [determines,SignedCoverStream.implies_exact]
  simp only [holds_append]
  refine forall_congr' fun d => ⟨?_,?_⟩
  · exact fun h x y => (cold_exact ..).mp (h ⟨x,zero_reads.mpr y⟩)
  · exact fun h xy => (cold_exact ..).mpr (h xy.1 (zero_reads.mp xy.2))

private theorem difference_kernel {F : Equations} {a b : Assignment} (ha : F.Holds a) (hb : F.Holds b) :
    (Adaptive.Orbit.kernel F).Holds (translate a b) := by
  apply (kernel_exact ..).mpr
  intro e he
  change ((e.vars.map fun v => a v + b v).sum : Bool) = false
  rw [List.sum_map_add]
  have ae : (e.vars.map a).sum = e.rhs := ha e he
  have be : (e.vars.map b).sum = e.rhs := hb e he
  rw [ae,be]
  cases e.rhs <;> rfl

theorem determined_agree {F : Equations} {s : Scope} {c : Clause Nat} (yes : determines F s c = true)
    {a b : Assignment} (ha : F.Holds a) (hb : F.Holds b) (same : observe s a = observe s b) :
    ∀ v ∈ rowNames c, a v = b v := by
  simp only [BinaryTorsoPath.TwoCut.ScopedFlips.restrict,Prod.mk.injEq] at same
  obtain ⟨first,second,third⟩ := same
  have zero : observe s (translate a b) = (false,false,false) := by
    change (a s.1 ^^ b s.1,a s.2.1 ^^ b s.2.1,a s.2.2 ^^ b s.2.2) = _
    rw [first,second,third]
    cases b s.1 <;> cases b s.2.1 <;> cases b s.2.2 <;> rfl
  have fixed := (determines_exact ..).mp yes _ (difference_kernel ha hb) zero
  intro v hv
  have h := fixed v hv
  change (a v ^^ b v) = false at h
  cases ha' : a v <;> cases hb' : b v <;> simp_all

private theorem clause_agree {a b : Assignment} (c : Clause Nat)
    (same : ∀ v ∈ rowNames c, a v = b v) : c.eval a = c.eval b := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    simp only [rowNames,List.map_cons,List.forall_mem_cons] at same
    rw [Clause.eval_cons,Clause.eval_cons,ih same.2]
    simp only [Literal.eval,same.1]

def group (p : State) (s : Scope) : CNF Nat := p.2.filter (determines p.1 s)

def blocked (p : State) (s : Scope) (a : Assignment) : Prop :=
  ∃ c ∈ group p s, c.eval a = false

def cell (p : State) (s : Scope) (w : Observation) : Bool :=
  (group p s).any fun c => AffineClauseVolume.compatibleDenials (p.1,(row s w,c))

def chart (p : State) (s : Scope) : ObservationTable := tabulate (cell p s)

private theorem compatibleDenials_exact (F : Equations) (c r : Clause Nat) :
    AffineClauseVolume.compatibleDenials (F,(c,r)) = true ↔
      ∃ a : Assignment, F.Holds a ∧ c.eval a = false ∧ r.eval a = false := by
  simp only [AffineClauseVolume.compatibleDenials,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,holds_append,deny_exact]
  exact exists_congr fun _ => by tauto

theorem chart_witness (p : State) (s : Scope) (w : Observation) :
    bit (chart p s) w = true ↔ ∃ a : Assignment, p.1.Holds a ∧ observe s a = w ∧ blocked p s a := by
  simp only [chart,bit_tabulate,cell,List.any_eq_true,compatibleDenials_exact,row_fails,blocked]
  constructor
  · rintro ⟨c,hc,a,ha,atWord,no⟩
    exact ⟨a,ha,atWord,c,hc,no⟩
  · rintro ⟨a,ha,atWord,c,hc,no⟩
    exact ⟨c,hc,a,ha,atWord,no⟩

theorem chart_reads {p : State} {s : Scope} {a : Assignment} (base : p.1.Holds a) :
    bit (chart p s) (observe s a) = true ↔ blocked p s a := by
  rw [chart_witness]
  constructor
  · rintro ⟨b,hb,same,c,hc,no⟩
    have member := (List.mem_filter.mp hc).2
    exact ⟨c,hc,(clause_agree c (determined_agree (F := p.1) member base hb same.symm)).trans no⟩
  · intro no
    exact ⟨a,base,rfl,no⟩

private theorem restricted_translate (s : Scope) (a d : Assignment) :
    observe s (translate a d) = shift (observe s a) (observe s d) := rfl

private theorem shift_twice (w d : Observation) : shift (shift w d) d = w := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨x,y,z⟩ := d
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

theorem permits_exact {p : State} {s : Scope} {d : Assignment} (kernel : (Adaptive.Orbit.kernel p.1).Holds d) :
    permits (chart p s) (observe s d) = true ↔
      ∀ a : Assignment, p.1.Holds a → (blocked p s a ↔ blocked p s (translate a d)) := by
  have move {a : Assignment} (ha : p.1.Holds a) := xor_board ha ((kernel_exact ..).mp kernel)
  rw [permits_iff]
  constructor
  · intro cert a base
    rw [← chart_reads base,← chart_reads (move base),restricted_translate,cert]
  · intro stable w
    apply Bool.eq_iff_iff.mpr
    have carry (v : Observation) (h : bit (chart p s) v = true) :
        bit (chart p s) (shift v (observe s d)) = true := by
      obtain ⟨a,ha,rfl,no⟩ := (chart_witness p s v).mp h
      rw [← restricted_translate]
      exact (chart_reads (move ha)).mpr ((stable a ha).mp no)
    exact ⟨carry w,fun h => shift_twice w (observe s d) ▸ carry _ h⟩

def small (c : Clause Nat) : Bool := Decidable.decide (c.length ≤ 3)

def chartScope (c : Clause Nat) : Scope := scopeAt (Adaptive.Orbit.padRow c)

def scopes (p : State) : List Scope := ((p.2.filter small).map chartScope).dedup

def uncovered (p : State) : CNF Nat := p.2.filter fun c => !((scopes p).any fun s => determines p.1 s c)

theorem uncovered_exact {p : State} {c : Clause Nat} :
    c ∈ uncovered p ↔ c ∈ p.2 ∧ ∀ s ∈ scopes p, determines p.1 s c ≠ true := by
  simp only [uncovered,List.mem_filter,Bool.not_eq_true',Bool.eq_false_iff]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h s hs yes
    exact h (List.any_eq_true.mpr ⟨s,hs,yes⟩)
  · intro h yes
    obtain ⟨s,hs,hit⟩ := List.any_eq_true.mp yes
    exact h s hs hit

theorem scope_has_names (c : Clause Nat) (short : c.length ≤ 3) : rowNames c ⊆ reads (chartScope c) := by
  rcases c with _ | ⟨x,_ | ⟨y,_ | ⟨z,rest⟩⟩⟩
  · simp [rowNames]
  · simp [rowNames,reads,chartScope,Adaptive.Orbit.padRow,scopeAt]
  · simp [rowNames,reads,chartScope,Adaptive.Orbit.padRow,scopeAt]
  · have empty : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
    subst rest
    simp [rowNames,reads,chartScope,Adaptive.Orbit.padRow,scopeAt]

theorem small_is_covered {p : State} {c : Clause Nat} (inForm : c ∈ p.2) (short : c.length ≤ 3) :
    ∃ s ∈ scopes p, c ∈ group p s := by
  have present : chartScope c ∈ scopes p :=
    List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨inForm,decide_eq_true short⟩))
  refine ⟨chartScope c,present,List.mem_filter.mpr ⟨inForm,?_⟩⟩
  apply (determines_exact ..).mpr
  intro d _ zero v used
  exact (cold_exact ..).mp (zero_reads.mpr zero) v (scope_has_names c short used)

def chartRows (p : State) (s : Scope) : Equations :=
  (normals (chart p s)).map (equation s)

def directions (p : State) : Equations :=
  Repair.directions (p.1,uncovered p) ++ (scopes p).flatMap (chartRows p)

private theorem chartRows_exact (p : State) (s : Scope) (d : Assignment) :
    (chartRows p s).Holds d ↔ permits (chart p s) (observe s d) = true := by
  rw [local_annihilator]
  simp only [chartRows,AffineSystem.Holds,List.forall_mem_map,equation_exact]

theorem directions_exact (p : State) (d : Assignment) :
    (directions p).Holds d ↔
      (Adaptive.Orbit.kernel p.1).Holds d ∧
      (∀ c ∈ uncovered p, ∀ a : Assignment, p.1.Holds a → c.eval (translate a d) = c.eval a) ∧
      (∀ s ∈ scopes p, ∀ a : Assignment, p.1.Holds a → (blocked p s a ↔ blocked p s (translate a d))) := by
  rw [directions,holds_append,Repair.directions_exact]
  have readsAll : AffineSystem.Holds ((scopes p).flatMap (chartRows p)) d ↔
      ∀ s ∈ scopes p, permits (chart p s) (observe s d) = true := by
    simp only [AffineSystem.Holds,List.forall_mem_flatMap]
    exact forall_congr' fun s => forall_congr' fun _ => chartRows_exact p s d
  rw [readsAll]
  constructor
  · rintro ⟨⟨kernel,outside⟩,charts⟩
    exact ⟨kernel,outside,fun s hs => (permits_exact (p := p) (s := s) kernel).mp (charts s hs)⟩
  · rintro ⟨kernel,outside,charts⟩
    exact ⟨⟨kernel,outside⟩,fun s hs => (permits_exact (p := p) (s := s) kernel).mpr (charts s hs)⟩

theorem directions_extend {p : State} {d : Assignment} (old : (Repair.directions p).Holds d) :
    (directions p).Holds d := by
  have ⟨kernel,stable⟩ := (Repair.directions_exact ..).mp old
  apply (directions_exact ..).mpr
  refine ⟨kernel,fun c hc => stable c (List.mem_filter.mp hc).1,?_⟩
  intro s _ a ha
  unfold blocked
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  rw [stable c (List.mem_filter.mp hc).1 a ha]

theorem directions_preserve {p : State} {a d : Assignment} (model : AffineUnitPropagation.Holds p a)
    (period : (directions p).Holds d) : AffineUnitPropagation.Holds p (translate a d) := by
  have ⟨kernel,free,aware⟩ := (directions_exact ..).mp period
  refine ⟨xor_board model.1 ((kernel_exact ..).mp kernel),?_⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  by_cases outside : c ∈ uncovered p
  · exact (free c outside a model.1).trans ((CNF.eval_eq_true_iff ..).mp model.2 c hc)
  · apply Bool.eq_true_of_not_eq_false
    intro bad
    have found : ∃ s ∈ scopes p, determines p.1 s c = true := by
      by_contra absent
      exact outside (uncovered_exact.mpr ⟨hc,fun s hs yes => absent ⟨s,hs,yes⟩⟩)
    obtain ⟨s,hs,yes⟩ := found
    have here : blocked p s (translate a d) := ⟨c,List.mem_filter.mpr ⟨hc,yes⟩,bad⟩
    obtain ⟨r,hr,no⟩ := (aware s hs a model.1).mpr here
    exact Bool.noConfusion (((CNF.eval_eq_true_iff ..).mp model.2 r (List.mem_filter.mp hr).1).symm.trans no)

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts
