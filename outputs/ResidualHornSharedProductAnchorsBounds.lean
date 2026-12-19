import ResidualHornSharedProductAnchors

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductAnchors

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseVolume (worlds nonempty_worlds mem_worlds)
open SharedJoinHardness (Frames Joint)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (same same_exact start)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference (Nested)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation
  (names_subset_iff local_covered proper_halves volume_le)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded

set_option maxHeartbeats 2550000
set_option maxRecDepth 18500

def momentNames (ns : Names) : Names := ns.map single ++ ns.flatMap fun u => ns.map (product u)

theorem single_mem {ns : Names} {u : Nat} (hu : u ∈ ns) : single u ∈ momentNames ns :=
  List.mem_append_left _ (List.mem_map_of_mem hu)

theorem product_mem {ns : Names} {u v : Nat} (hu : u ∈ ns) (hv : v ∈ ns) : product u v ∈ momentNames ns :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨u,hu,List.mem_map_of_mem hv⟩)

def boardNames (p : Frames) : Names := XORSAT.labels (lift p) ++ momentNames (coordinateNames p)

def Scoped (ctx : Context) (ns : Names) : Prop := momentNames ctx.1 ⊆ ns ∧ Support.Local ns ctx.2.2

theorem pair_scope {p : Frames} {uv : ProductClosure.Pair} (used : uv ∈ (prepare p).2.1) :
    uv.1 ∈ (prepare p).1 ∧ uv.2 ∈ (prepare p).1 := by
  obtain ⟨u,v⟩ := uv
  have h := ProductClosure.mem_pairs.mp used
  exact ⟨h.1,h.2.1⟩

private theorem pool_scoped (p : Frames) : Support.Local (boardNames p) (prepare p).2.2 := by
  intro e he v hv
  obtain ⟨⟨x,y⟩,used,law⟩ := List.mem_flatMap.mp (List.mem_dedup.mp he)
  obtain ⟨mask,b,rfl,_⟩ := ProductClosure.law_mem.mp law
  obtain ⟨hx,hy⟩ := pair_scope (p := p) used
  have heads : single x ∈ boardNames p ∧ single y ∈ boardNames p ∧ product x y ∈ boardNames p :=
    ⟨List.mem_append_right _ (single_mem hx),List.mem_append_right _ (single_mem hy),
      List.mem_append_right _ (product_mem hx hy)⟩
  obtain ⟨a,c,d⟩ := mask
  cases a <;> cases c <;> cases d <;>
    simp [ProductClosure.row,ProductClosure.selected] at hv <;> aesop

theorem prepare_scoped (p : Frames) : Scoped (prepare p) (boardNames p) :=
  ⟨fun _ hv => List.mem_append_right _ hv,pool_scoped p⟩

private theorem join_pair_scope {ns : Names} {F G : Equations}
    (left : Support.Local ns F) (right : Support.Local ns G) : Support.Local ns (Envelope.join (pair F G)) := by
  apply Envelope.join_local
  apply names_subset_iff.mpr
  intro t used
  simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact left
  · exact right

theorem initial_scope (p : Frames) : Support.Local (boardNames p) (ProductClosure.close p) := by
  intro e he v hv
  rcases List.mem_append.mp he with old | new
  · exact List.mem_append_left _ (XORSAT.mem_labels.mpr ⟨e,old,hv⟩)
  · exact (pool_scoped p) e (List.mem_filter.mp new).1 hv

private theorem pins_scope {ctx : Context} {ns : Names} (sc : Scoped ctx ns) {u : Nat} (hu : u ∈ ctx.1)
    (b : Bool) : Support.Local ns (pins ctx.1 u b) := by
  intro e he w hw
  rcases List.mem_cons.mp he with rfl | later
  · have eq : w = single u := by simpa [AffineClauseLearning.pin] using hw
    exact eq ▸ sc.1 (single_mem hu)
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp later
    have productSeen := sc.1 (product_mem hu hv)
    have singleton := sc.1 (single_mem hv)
    cases b <;> simp [anchorRow] at hw
    · exact hw ▸ productSeen
    · exact hw.elim (fun eq => eq ▸ productSeen) (fun eq => eq ▸ singleton)

theorem branch_scope {ctx : Context} {ns : Names} (sc : Scoped ctx ns) {F : Equations}
    (input : Support.Local ns F) {u : Nat} (hu : u ∈ ctx.1) (b : Bool) :
    Support.Local ns (branch ctx F u b) := by
  intro e he w hw
  rcases List.mem_append.mp he with h | fresh
  · exact (List.mem_append.mp h).elim (fun p => pins_scope sc hu b e p hw) (fun f => input e f hw)
  · exact sc.2 e (List.mem_filter.mp fresh).1 hw

private theorem pooled_scope {ctx : Context} {ns : Names} (sc : Scoped ctx ns) {F : Equations}
    (input : Support.Local ns F) : Support.Local ns (harvest ctx F ++ F) := by
  intro e he v hv
  rcases List.mem_append.mp he with family | old
  · obtain ⟨u,hu,fromAnchor⟩ := List.mem_flatMap.mp family
    exact join_pair_scope (branch_scope sc input hu false) (branch_scope sc input hu true) e fromAnchor hv
  · exact input e old hv

theorem sweep_scope {ctx : Context} {ns : Names} (sc : Scoped ctx ns) {F : Equations}
    (input : Support.Local ns F) : Support.Local ns (sweep ctx F) := by
  by_cases h : same (next ctx F) F = true
  · simpa [sweep,h] using input
  · rw [show sweep ctx F = next ctx F by simp [sweep,h]]
    exact Envelope.join_local (Envelope.start_names (pooled_scope sc input))

theorem sweep_size {ctx : Context} {ns : Names} (sc : Scoped ctx ns) {F : Equations}
    (input : Support.Local ns F) :
    (AffineRows.encSystem (sweep ctx F)).length ≤ max (AffineRows.encSystem F).length (Envelope.boardBudget ns) := by
  by_cases h : same (next ctx F) F = true
  · simp [sweep,h]
  · rw [show sweep ctx F = next ctx F by simp [sweep,h]]
    exact (Envelope.compress_bounded (pooled_scope sc input)).trans (Nat.le_max_right ..)

theorem iterate_scope {ctx : Context} {ns : Names} (sc : Scoped ctx ns) {F : Equations}
    (input : Support.Local ns F) (n : Nat) : Support.Local ns ((sweep ctx)^[n] F) := by
  induction n with
  | zero => exact input
  | succ n ih => rw [Function.iterate_succ_apply']; exact sweep_scope sc ih

theorem iterate_size {ctx : Context} {ns : Names} (sc : Scoped ctx ns) {F : Equations}
    (input : Support.Local ns F) (n : Nat) :
    (AffineRows.encSystem ((sweep ctx)^[n] F)).length ≤
      max (AffineRows.encSystem F).length (Envelope.boardBudget ns) := by
  induction n with
  | zero => exact Nat.le_max_left ..
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (sweep_size sc (iterate_scope sc input n)).trans (max_le ih (Nat.le_max_right ..))

private theorem dead_fixed {ctx : Context} {F : Equations} (dead : ¬ XORSAT.Satisfiable F) : sweep ctx F = F := by
  exact (sweep_fixed_iff ctx F).mpr (fun _ _ a on => (dead ⟨a,on⟩).elim)

theorem sweep_halves {ctx : Context} {ns : Names} (sc : Scoped ctx ns) {F : Equations}
    (input : Support.Local ns F) (moved : sweep ctx F ≠ F) :
    2*(worlds ns.toFinset (sweep ctx F)).card ≤ (worlds ns.toFinset F).card := by
  by_cases live : XORSAT.Satisfiable (sweep ctx F)
  · have strict : same (sweep ctx F) F ≠ true := by
      by_cases h : same (next ctx F) F = true
      · exact (moved (by simp [sweep,h])).elim
      · simp [sweep,h]
    exact proper_halves (local_covered input) (local_covered (sweep_scope sc input)) (sweep_inherits ctx F) strict live
  · have empty : (worlds ns.toFinset (sweep ctx F)).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun a h => live ⟨_,mem_worlds.mp h⟩)
    simp [empty]

theorem fixed_from_volume {ctx : Context} {ns : Names} (sc : Scoped ctx ns) {n : Nat} {F : Equations}
    (input : Support.Local ns F) (room : (worlds ns.toFinset F).card < 2^n) :
    sweep ctx ((sweep ctx)^[n] F) = (sweep ctx)^[n] F := by
  induction n generalizing F with
  | zero =>
    apply dead_fixed
    intro live
    have pos := Finset.card_pos.mpr ((nonempty_worlds (local_covered input)).mpr live)
    exact (Nat.not_lt_of_ge pos) (by simpa using room)
  | succ n ih =>
    by_cases fixed : sweep ctx F = F
    · rw [Function.iterate_fixed fixed]
      exact fixed
    · rw [Function.iterate_succ_apply]
      apply ih (sweep_scope sc input)
      have half := sweep_halves sc input fixed
      rw [pow_succ] at room
      omega

abbrev Setup := (Context × Names) × Equations

def setup (p : Frames) : Setup :=
  let q := ProductClosure.prepare p
  let ns := coordinateNames p
  (( (ns,q.2), XORSAT.labels q.1 ++ momentNames ns),ProductClosure.install q (ProductClosure.finish q).1)

def refineBoard (p : Frames) : Equations :=
  let setup := setup p
  (sweep setup.1.1)^[setup.1.2.length+1] setup.2

theorem refine_fixed (p : Frames) : sweep (prepare p) (refineBoard p) = refineBoard p := by
  apply fixed_from_volume (prepare_scoped p) (initial_scope p)
  change (worlds (boardNames p).toFinset (ProductClosure.close p)).card < 2^((boardNames p).length+1)
  have initial := volume_le (boardNames p) (ProductClosure.close p)
  have positive : 0 < 2^(boardNames p).length := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega

theorem refine_inherits (p : Frames) : Nested (ProductClosure.close p) (refineBoard p) :=
  iterate_inherits (prepare p) (ProductClosure.close p) _

theorem refine_keeps_anchors (p : Frames) {u : Nat} (used : u ∈ coordinateNames p) :
    Nested (atAnchor (prepare p) (ProductClosure.close p) u) (refineBoard p) := by
  change Nested (atAnchor (prepare p) (ProductClosure.close p) u)
    ((sweep (prepare p))^[(boardNames p).length+1] (ProductClosure.close p))
  rw [Function.iterate_succ_apply]
  exact fun a ha => sweep_keeps_anchors (prepare p) (ProductClosure.close p) used a
    (iterate_inherits (prepare p) (sweep (prepare p) (ProductClosure.close p)) (boardNames p).length a ha)

theorem refine_coupled_iff {p : Frames} (thin : Thin p.1) :
    Joint p ↔ ∃ a,(refineBoard p).Holds a ∧ Coupled (coordinateNames p) a := by
  constructor
  · intro m
    obtain ⟨a,model,coupled⟩ := (ProductClosure.close_coupled_iff thin).mp m
    exact ⟨a,iterate_preserves (fun _ h => pair_scope h) _ model coupled,coupled⟩
  · rintro ⟨a,model,coupled⟩
    exact (ProductClosure.close_coupled_iff thin).mpr ⟨a,refine_inherits p a model,coupled⟩

def decideAt (p : Frames) : Option Bool :=
  let F := refineBoard p
  if XORSAT.solve F then
    if ProductClosure.tight F (prepare p).2.1 then some true else none
  else some false

def solve (p : Frames) : Option Bool := if p.1.all binaryCheck then decideAt p else none

theorem solve_exact {p : Frames} {b : Bool} (got : solve p = some b) : b = true ↔ Joint p := by
  by_cases allowed : p.1.all binaryCheck = true
  · have thin : Thin p.1 := fun r hr => of_decide_eq_true (List.all_eq_true.mp allowed r hr)
    by_cases live : XORSAT.solve (refineBoard p) = true
    · by_cases real : ProductClosure.tight (refineBoard p) (prepare p).2.1 = true
      · have value : b = true := by simpa [solve,decideAt,allowed,live,real,eq_comm] using got
        obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp live
        have couples : Coupled (coordinateNames p) a :=
          ProductClosure.all_products ((ProductClosure.tight_exact ..).mp real a ha)
        exact ⟨fun _ => (refine_coupled_iff thin).mpr ⟨a,ha,couples⟩,fun _ => value⟩
      · simp [solve,decideAt,allowed,live,real] at got
    · have value : b = false := by simpa [solve,decideAt,allowed,live,eq_comm] using got
      subst b
      simp only [Bool.false_eq_true,false_iff]
      intro h
      obtain ⟨a,ha,_⟩ := (refine_coupled_iff thin).mp h
      exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,ha⟩)
  · simp [solve,allowed] at got

theorem solve_extends {p : Frames} {b : Bool} (prior : ProductClosure.solve p = some b) : solve p = some b := by
  by_cases allowed : p.1.all binaryCheck = true
  · have answered : ProductClosure.decideAt (ProductClosure.prepare p) = some b := by
      simpa only [ProductClosure.solve,allowed,ite_true] using prior
    change (if XORSAT.solve (ProductClosure.close p) then
        if ProductClosure.tight (ProductClosure.close p) (prepare p).2.1 then some true else none
      else some false) = some b at answered
    by_cases live : XORSAT.solve (ProductClosure.close p) = true
    · by_cases tight : ProductClosure.tight (ProductClosure.close p) (prepare p).2.1 = true
      · have value : b = true := by simpa [live,tight,eq_comm] using answered
        subst b
        have thin : Thin p.1 := fun r hr => of_decide_eq_true (List.all_eq_true.mp allowed r hr)
        obtain ⟨a,h,couples⟩ := (refine_coupled_iff thin).mp ((ProductClosure.solve_exact prior).mp rfl)
        have stillLive := (XORSAT.solve_eq_true_iff _).mpr ⟨a,h⟩
        have stillTight : ProductClosure.tight (refineBoard p) (prepare p).2.1 = true := by
          apply (ProductClosure.tight_exact ..).mpr
          intro z hz
          exact (ProductClosure.tight_exact ..).mp tight z (refine_inherits p z hz)
        simp [solve,decideAt,allowed,stillLive,stillTight]
      · simp [live,tight] at answered
    · have value : b = false := by simpa [live,eq_comm] using answered
      subst b
      have stillDead : ¬ XORSAT.solve (refineBoard p) = true := by
        intro yes
        obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp yes
        exact live ((XORSAT.solve_eq_true_iff _).mpr ⟨a,refine_inherits p a ha⟩)
      simp [solve,decideAt,allowed,stillDead]
  · simp [ProductClosure.solve,allowed] at prior

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.ProductAnchors
