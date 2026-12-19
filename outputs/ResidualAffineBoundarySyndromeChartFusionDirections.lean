import ResidualAffineBoundarySyndromeChartFusion

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineRelativeBasis (holds_append)
open BinaryTorsoPath.TwoCut.ScopedFlips (Scope bit bit_tabulate shift permits permits_iff equation_exact local_annihilator)

local notation "observe" => BinaryTorsoPath.TwoCut.ScopedFlips.restrict
local notation "translate" => FlipNormalization.xor

set_option maxHeartbeats 1700000

theorem step_property {F : Equations} {ss : List Scope} {es : List Entry} {P : Entry → Prop}
    (old : ∀ e ∈ es, P e)
    (union : ∀ l r e, fuse F ss l r = some e → P l → P r → P e) :
    ∀ e ∈ step F ss es, P e := by
  cases h : pick F ss es with
  | none => simpa only [step,h,Option.elim_none] using old
  | some p =>
    obtain ⟨l,r,hl,hr,made⟩ := pick_spec h
    have left : l ∈ es := List.mem_iff_getElem?.mpr ⟨_,hl⟩
    have right : r ∈ es := (List.drop_sublist ..).subset (List.mem_iff_getElem?.mpr ⟨_,hr⟩)
    intro e used
    simp only [step,h,Option.elim_some,List.mem_cons] at used
    rcases used with rfl | later
    · exact union l r p.2 made (old l left) (old r right)
    · exact old e ((withoutPair_sublist ..).subset later)

theorem iterate_property {F : Equations} {ss : List Scope} {es : List Entry} {P : Entry → Prop}
    (old : ∀ e ∈ es, P e)
    (union : ∀ l r e, fuse F ss l r = some e → P l → P r → P e) (n : Nat) :
    ∀ e ∈ (step F ss)^[n] es, P e := by
  induction n with
  | zero => exact old
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_property ih union

def observations (p : State) : List Entry := close p.1 (catalog p) (Normalize.observations p)

theorem observation_preserves {p : State} {a : Assignment} (base : p.1.Holds a) :
    BlocksAny (observations p) a ↔ BlocksAny (Normalize.observations p) a := close_exact base _ _

theorem formula_exact {p : State} {a : Assignment} (base : p.1.Holds a) :
    p.2.eval a = true ↔ (uncovered p).eval a = true ∧ ¬ BlocksAny (observations p) a := by
  rw [observation_preserves base]
  exact Normalize.formula_exact base

def Realized (F : Equations) (e : Entry) : Prop :=
  ∀ w : Observation, bit e.2 w = true → ∃ a : Assignment, F.Holds a ∧ observe e.1 a = w

private theorem base_realized (p : State) : ∀ e ∈ Normalize.observations p, Realized p.1 e := by
  intro e used w yes
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp used
  simp only [groupAt,bit_tabulate,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
  obtain ⟨g,hg,coords,hit⟩ := yes
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,ha,read,_⟩ := (reframe_witness ..).mp hit
  exact ⟨a,ha,coords ▸ read⟩

theorem fused_realized (p : State) : ∀ e ∈ observations p, Realized p.1 e := by
  apply iterate_property (base_realized p)
  intro l r e yes _ _
  obtain ⟨s,_,_,rfl⟩ := fuse_spec yes
  intro w allowed
  obtain ⟨a,ha,seen,_⟩ := (combine_witness ..).mp allowed
  exact ⟨a,ha,seen⟩

private theorem observe_translate (e : Entry) (a d : Assignment) :
    observe e.1 (translate a d) = shift (observe e.1 a) (observe e.1 d) := rfl

private theorem shift_twice (w d : Observation) : shift (shift w d) d = w := by
  obtain ⟨a,b,c⟩ := w
  obtain ⟨x,y,z⟩ := d
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> rfl

theorem permits_exact {F : Equations} {e : Entry} {d : Assignment} (seen : Realized F e) :
    permits e.2 (observe e.1 d) = true ↔ Carries F d e e := by
  rw [permits_iff]
  constructor
  · intro enabled a _
    unfold BlocksAt
    rw [observe_translate]
    exact iff_of_eq (congrArg (· = true) (enabled (observe e.1 a)))
  · intro stable w
    apply Bool.eq_iff_iff.mpr
    have carry (v : Observation) (h : bit e.2 v = true) :
        bit e.2 (shift v (observe e.1 d)) = true := by
      obtain ⟨a,ha,rfl⟩ := seen v h
      rw [← observe_translate]
      exact (stable a ha).mp h
    exact ⟨carry w,fun h => shift_twice w (observe e.1 d) ▸ carry _ h⟩

def directions (p : State) : Equations :=
  Repair.directions (p.1,uncovered p) ++ (observations p).flatMap entryRows

theorem directions_exact (p : State) (d : Assignment) :
    (directions p).Holds d ↔ (Adaptive.Orbit.kernel p.1).Holds d ∧
      (∀ c ∈ uncovered p, ∀ a : Assignment, p.1.Holds a → c.eval (translate a d) = c.eval a) ∧
      (∀ e ∈ observations p, Carries p.1 d e e) := by
  rw [directions,holds_append,Repair.directions_exact]
  have reads : AffineSystem.Holds ((observations p).flatMap entryRows) d ↔
      ∀ e ∈ observations p, permits e.2 (observe e.1 d) = true := by
    simp only [AffineSystem.Holds,List.forall_mem_flatMap]
    refine forall_congr' fun e => forall_congr' fun _ => ?_
    rw [local_annihilator]
    simp only [entryRows,List.forall_mem_map,equation_exact]
  rw [reads]
  constructor
  · rintro ⟨⟨kernel,free⟩,cert⟩
    exact ⟨kernel,free,fun e he => (permits_exact (d := d) (fused_realized p e he)).mp (cert e he)⟩
  · rintro ⟨kernel,free,cert⟩
    exact ⟨⟨kernel,free⟩,fun e he => (permits_exact (d := d) (fused_realized p e he)).mpr (cert e he)⟩

theorem directions_extend {p : State} {d : Assignment} (old : (Normalize.directions p).Holds d) :
    (directions p).Holds d := by
  obtain ⟨kernel,free,cert⟩ := (Normalize.directions_exact ..).mp old
  refine (directions_exact ..).mpr ⟨kernel,free,?_⟩
  apply iterate_property cert
  intro l r e hit left right
  obtain ⟨s,_,ready,rfl⟩ := fuse_spec hit
  intro a ha
  have hb := AffineTriangularPivots.xor_board ha ((kernel_exact ..).mp kernel)
  exact (combine_exact ready ha).trans ((or_congr (left a ha) (right a ha)).trans (combine_exact ready hb).symm)

theorem directions_preserve {p : State} {a d : Assignment} (model : AffineUnitPropagation.Holds p a)
    (cert : (directions p).Holds d) : AffineUnitPropagation.Holds p (translate a d) := by
  obtain ⟨kernel,free,stable⟩ := (directions_exact ..).mp cert
  have moved := AffineTriangularPivots.xor_board model.1 ((kernel_exact ..).mp kernel)
  obtain ⟨outside,clear⟩ := (formula_exact model.1).mp model.2
  refine ⟨moved,(formula_exact moved).mpr ⟨?_,?_⟩⟩
  · exact (CNF.eval_eq_true_iff ..).mpr
      fun c hc => (free c hc a model.1).trans ((CNF.eval_eq_true_iff ..).mp outside c hc)
  · rintro ⟨e,he,bad⟩
    exact clear ⟨e,he,(stable e he a model.1).mpr bad⟩

theorem singleton_directions_exact {p : State} {e : Entry} (single : observations p = [e])
    (covered : uncovered p = []) (d : Assignment) : (directions p).Holds d ↔
    (Adaptive.Orbit.kernel p.1).Holds d ∧
      ∀ a : Assignment, p.1.Holds a → (p.2.eval a = true ↔ p.2.eval (translate a d) = true) := by
  rw [directions_exact]
  simp only [single,covered,List.not_mem_nil,false_implies,implies_true,true_and,List.forall_mem_singleton,Carries]
  refine and_congr_right fun kernel => forall_congr' fun a => forall_congr' fun ha => ?_
  have hb := AffineTriangularPivots.xor_board ha ((kernel_exact ..).mp kernel)
  have one (b : Assignment) (h : p.1.Holds b) : p.2.eval b = true ↔ ¬ BlocksAt e b := by
    rw [formula_exact h,covered,single]
    simp [BlocksAny,CNF.eval_nil]
  rw [one _ ha,one _ hb]
  tauto

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion
