import ResidualLinearPacketSyndromeWedgeBinaryReadoutWidth
import BinaryCoreBarrier

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout.AffineSplit

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open BoundaryStates (MajorityClosed majority)
open CanonicalResidual.AffineSharedElimination
open scoped Cslib.Complexity.XORSAT.Dense

set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

def names (p : Batch) : List Nat := XORSAT.labels (p.1 ++ p.2)

def shared (p : Batch) : Tape × Bool := scan (pack p).1 (pack p).2.1

def reduced (p : Batch) (e : Eqn) : XORSAT.Dense.Row := replay (shared p).1 (rowAt p e)

def freeSupport (p : Batch) (e : Eqn) : List Nat := support (names p) (reduced p e).coeffs

def phaseShift (p : Batch) (e : Eqn) : Bool := (reduced p e).rhs + e.rhs

def parity (xs : List Nat) (a : Nat → Bool) : Bool := (xs.map a).sum

def Fiber (F : Equations) (e : Eqn) (b : Bool) (a : Nat → Bool) : Prop :=
  F.Holds a ∧ parity e.vars a = b

private theorem pack_count (p : Batch) : (pack p).1 = (names p).length := by
  rw [pack_eq]
  rfl

theorem variables_nodup (p : Batch) (e : Eqn) : (freeSupport p e).Nodup :=
  (XORSAT.nodup_labels _).sublist (support_sublist _ _)

theorem variables_scope (p : Batch) (e : Eqn) : freeSupport p e ⊆ names p :=
  (support_sublist _ _).subset

theorem reduced_exact {p : Batch} {e : Eqn} (he : e ∈ p.2)
    {a : Nat → Bool} (ha : p.1.Holds a) :
    parity e.vars a = parity (freeSupport p e) a + phaseShift p e := by
  have rowWidth : (rowAt p e).coeffs.length = (pack p).1 := by
    rw [pack_count]
    exact List.length_map _
  have size : ((names p).map a).length = (pack p).1 := (List.length_map _).trans (pack_count p).symm
  have eq := replay_exact (width p) rowWidth size
  rw [scan_recovers (width p) size ((map_holds p a).mpr ha)] at eq
  change AffineSharedElimination.residual (reduced p e) ((names p).map a) = AffineSharedElimination.residual (rowAt p e) ((names p).map a) at eq
  have raw : AffineSharedElimination.residual (rowAt p e) ((names p).map a) = parity e.vars a + e.rhs := by
    unfold AffineSharedElimination.residual rowAt names parity
    rw [XORSAT.dot_compile_row (p.1 ++ p.2) e (List.mem_append_right _ he) a]
  rw [raw,AffineSharedElimination.residual,dot_support] at eq
  have move (x y z w : Bool) (h : x + y = z + w) : z = x + (y + w) := by
    cases x <;> cases y <;> cases z <;> cases w <;> revert h <;> decide
  exact move _ _ _ _ eq

theorem variables_jointly_free (p : Batch) (live : XORSAT.Satisfiable p.1) (d : Nat → Bool) :
    ∃ a, p.1.Holds a ∧ ∀ e w, w ∈ freeSupport p e → a w = d w := by
  let seed := (names p).map d
  have sz : seed.length = (pack p).1 := (List.length_map _).trans (pack_count p).symm
  have tapeSz : (shared p).1.length = (pack p).1 := tape_length .. 
  have ready : (shared p).2 = true := (run_live p).mpr live
  obtain ⟨a,ha⟩ := labels_assignment (names p) (XORSAT.nodup_labels _) (lift (shared p).1 seed)
    ((lift_length (sz.trans tapeSz.symm)).trans (tapeSz.trans (pack_count p)))
  have valid := (scan_lift_iff (width p) sz).mpr ready
  refine ⟨a,(map_holds p a).mp (ha.symm ▸ valid),?_⟩
  intro e w hw
  obtain ⟨i,wi,active⟩ := support_mem.mp hw
  have free : (shared p).1[i]? = some none := replay_free active
  have h := congrArg (fun xs : List Bool => xs[i]?) ha
  rw [lift_free (sz.trans tapeSz.symm) free, List.getElem?_map,wi] at h
  simpa [seed,List.getElem?_map,wi] using h

private theorem switch (x c b : Bool) : x + c = b ↔ x = b + c := by
  cases x <;> cases c <;> cases b <;> decide

theorem fiber_exact {p : Batch} {e : Eqn} (he : e ∈ p.2) (b : Bool) (a : Nat → Bool) :
    Fiber p.1 e b a ↔ p.1.Holds a ∧ parity (freeSupport p e) a = b + phaseShift p e := by
  unfold Fiber
  exact and_congr_right fun ha => by rw [reduced_exact he ha,switch]

private theorem zero_parity {xs : List Nat} {a : Nat → Bool} (off : ∀ w ∈ xs, a w = false) :
    parity xs a = false := by
  unfold parity
  rw [List.map_congr_left (g := fun _ => false) off,sum_zero]

theorem two_free_names_of_majority {p : Batch} {e : Eqn} (he : e ∈ p.2)
    (live : XORSAT.Satisfiable p.1) (closed : ∀ b, MajorityClosed (Fiber p.1 e b)) :
    (freeSupport p e).length ≤ 2 := by
  by_contra! wide
  let xs := freeSupport p e
  let b := true + phaseShift p e
  have phase : b + phaseShift p e = true := by
    dsimp only [b]
    cases phaseShift p e <;> rfl
  let pins : List (Nat × Bool) := xs.map (fun w => (w,false))
  have tests : BoundaryStates.PairTests (Fiber p.1 e b) pins := by
    intro pairs small subset
    have unused : ∃ v ∈ xs, v ∉ pairs.map Prod.fst := by
      by_contra! incl
      have limit := (variables_nodup p e).length_le_of_subset incl
      rw [List.length_map] at limit
      omega
    obtain ⟨v,hv,avoids⟩ := unused
    obtain ⟨a,ha,same⟩ := variables_jointly_free p live (· == v)
    have value : parity xs a = true := by
      unfold parity
      rw [List.map_congr_left (g := (· == v)) (same e)]
      exact sum_single _ (variables_nodup p e) hv
    refine ⟨a,(fiber_exact he b a).mpr ⟨ha,phase.symm ▸ value⟩,?_⟩
    intro binding hb
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (subset binding hb)
    have distinct : w ≠ v := fun eq => avoids (eq ▸ List.mem_map_of_mem hb)
    exact (same e w hw).trans (beq_eq_false_iff_ne.mpr distinct)
  obtain ⟨a,ha,all⟩ := BoundaryStates.extendFromPairTests _ (closed b) pins tests
  have odd := ((fiber_exact he b a).mp ha).2.trans phase
  have even : parity xs a = false := zero_parity fun w hw => all (w,false) (List.mem_map_of_mem hw)
  exact Bool.false_ne_true (even.symm.trans odd)

theorem two_free_names_of_binary {p : Batch} {e : Eqn} (he : e ∈ p.2)
    (live : XORSAT.Satisfiable p.1)
    (convert : ∀ b, ∃ G, AffineWidthTwo.Narrow G ∧ ∀ a, Fiber p.1 e b a ↔ G.Holds a) :
    (freeSupport p e).length ≤ 2 := by
  apply two_free_names_of_majority he live
  intro b a d c ha hd hc
  obtain ⟨G,width,exact'⟩ := convert b
  exact (exact' _).mpr (AffineWidthTwo.majorityClosed_narrow width a d c
    ((exact' _).mp ha) ((exact' _).mp hd) ((exact' _).mp hc))

theorem small_test_equivalent {p : Batch} {e : Eqn} (he : e ∈ p.2)
    (live : XORSAT.Satisfiable p.1) (closed : ∀ b, MajorityClosed (Fiber p.1 e b)) :
    ∃ xs ⊆ names p, xs.length ≤ 2 ∧ ∃ shift : Bool,
      ∀ a, p.1.Holds a → parity e.vars a = parity xs a + shift :=
  ⟨freeSupport p e,variables_scope p e,two_free_names_of_majority he live closed,
    phaseShift p e,fun _ ha => reduced_exact he ha⟩

private theorem two_outside {xs ys : List Nat} (unique : xs.Nodup)
    (wide : 3 < xs.length) (small : ys.length ≤ 2) :
    ∃ x ∈ xs, ∃ y ∈ xs, x ∉ ys ∧ y ∉ ys ∧ x ≠ y := by
  have outside : ∃ x ∈ xs, x ∉ ys := by
    by_contra! all
    have := unique.length_le_of_subset all
    omega
  obtain ⟨x,hx,nx⟩ := outside
  have other : ∃ y ∈ xs, y ∉ x :: ys := by
    by_contra! all
    have bound := unique.length_le_of_subset all
    simp only [List.length_cons] at bound
    omega
  obtain ⟨y,hy,ny⟩ := other
  exact ⟨x,hx,y,hy,nx,fun h => ny (List.mem_cons_of_mem _ h),
    fun h => ny (List.mem_cons.mpr (Or.inl h.symm))⟩

theorem wide_coordinate_blocks_single_split {p : Batch} {e : Eqn} {v : Nat} (he : e ∈ p.2)
    (hv : (⟨[v],false⟩ : Eqn) ∈ p.2)
    (live : XORSAT.Satisfiable p.1) (wide : 3 < (freeSupport p ⟨[v],false⟩).length) :
    ¬ ∀ b, MajorityClosed (Fiber p.1 e b) := by
  intro closed
  let row : Eqn := ⟨[v],false⟩
  let ds := freeSupport p row
  let qs := freeSupport p e
  let branch := phaseShift p e
  obtain ⟨x,hx,y,hy,nx,ny,xy⟩ := two_outside (variables_nodup p row) wide
    (two_free_names_of_majority he live closed)
  obtain ⟨a,ha,ra⟩ := variables_jointly_free p live (fun _ => false)
  obtain ⟨d,hd,rd⟩ := variables_jointly_free p live (· == x)
  obtain ⟨c,hc,rc⟩ := variables_jointly_free p live (· == y)
  have stay (m : Nat → Bool) (hm : p.1.Holds m) (clear : ∀ w ∈ qs, m w = false) :
      Fiber p.1 e branch m :=
    ⟨hm,by rw [reduced_exact he hm,zero_parity clear]; change false + phaseShift p e = phaseShift p e; cases phaseShift p e <;> rfl⟩
  have ma := stay a ha (ra e)
  have md := stay d hd (fun w h => (rd e w h).trans
    (beq_eq_false_iff_ne.mpr (fun eq => nx (eq ▸ h))))
  have mc := stay c hc (fun w h => (rc e w h).trans
    (beq_eq_false_iff_ne.mpr (fun eq => ny (eq ▸ h))))
  obtain ⟨hm,_⟩ := closed branch a d c ma md mc
  have read (m : Nat → Bool) (h : p.1.Holds m) : m v = parity ds m + phaseShift p row := by
    have eq := reduced_exact hv h
    change m v + (0 : Bool) = parity ds m + phaseShift p row at eq
    simpa only [add_zero] using eq
  have vd : parity ds d = true := by
    unfold parity
    rw [List.map_congr_left (g := (· == x)) (rd row)]
    exact sum_single _ (variables_nodup p row) hx
  have vc : parity ds c = true := by
    unfold parity
    rw [List.map_congr_left (g := (· == y)) (rc row)]
    exact sum_single _ (variables_nodup p row) hy
  have vmajor : parity ds (fun w => majority (a w) (d w) (c w)) = false := by
    apply zero_parity
    intro w hw
    rw [ra row w hw,rd row w hw,rc row w hw]
    by_cases eq : w = x
    · subst w
      simp [majority,beq_eq_false_iff_ne.mpr xy]
    · simp [majority,beq_eq_false_iff_ne.mpr eq]
  have same := read _ hm
  change majority (a v) (d v) (c v) = _ at same
  rw [read a ha,read d hd,read c hc,vd,vc,zero_parity (ra row),vmajor] at same
  have impossible (z : Bool) : majority (false + z) (true + z) (true + z) ≠ false + z := by
    cases z <;> decide
  exact impossible _ same

theorem projected_twoCNF_majority {V : Type} {P : (Nat → Bool) → Prop}
    (f : CNF V) (width : ∀ r ∈ f, r.length ≤ 2) (keep : Nat → V)
    (exact' : ∀ a, P a ↔ ∃ u : V → Bool, f.eval u = true ∧ ∀ v, u (keep v) = a v) :
    MajorityClosed P := by
  intro a b c ha hb hc
  obtain ⟨x,sx,hx⟩ := (exact' a).mp ha
  obtain ⟨y,sy,hy⟩ := (exact' b).mp hb
  obtain ⟨z,sz,hz⟩ := (exact' c).mp hc
  apply (exact' _).mpr
  refine ⟨fun v => majority (x v) (y v) (z v),
    BinaryCoreSummary.widthTwo_majority f width x y z sx sy sz,?_⟩
  intro v
  change majority (x (keep v)) (y (keep v)) (z (keep v)) = _
  rw [hx,hy,hz]

theorem wide_coordinate_blocks_projected_split {p : Batch} {e : Eqn} {v : Nat} (he : e ∈ p.2)
    (hv : (⟨[v],false⟩ : Eqn) ∈ p.2)
    (live : XORSAT.Satisfiable p.1) (wide : 3 < (freeSupport p ⟨[v],false⟩).length)
    {V : Type} (keep : Nat → V) :
    ¬ ∀ b, ∃ f : CNF V, (∀ r ∈ f, r.length ≤ 2) ∧
      ∀ a, Fiber p.1 e b a ↔ ∃ u : V → Bool, f.eval u = true ∧ ∀ i, u (keep i) = a i := by
  intro convert
  apply wide_coordinate_blocks_single_split he hv live wide
  intro b
  obtain ⟨f,width,exact'⟩ := convert b
  exact projected_twoCNF_majority f width keep exact'

def marked (F : Equations) (e : Eqn) (b : Bool) : Equations := ⟨e.vars,b⟩ :: F

theorem marked_exact (F : Equations) (e : Eqn) (b : Bool) (a : Nat → Bool) :
    (marked F e b).Holds a ↔ Fiber F e b a := by
  simpa only [marked,AffineSystem.Holds,List.forall_mem_cons,Fiber,parity,AffineEquation.Holds]
    using (and_comm (a := parity e.vars a = b) (b := F.Holds a))

open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource.BinaryReadout
  (wide_readout_witness)

theorem board_majority_exact (F : Equations) :
    AffineWidthTwo.Narrow (board F) ↔ MajorityClosed F.Holds := by
  constructor
  · intro narrow a b c ha hb hc
    exact (board_exact F _).mp (AffineWidthTwo.majorityClosed_narrow narrow a b c
      ((board_exact F _).mpr ha) ((board_exact F _).mpr hb) ((board_exact F _).mpr hc))
  · intro closed e he
    by_contra! wide
    obtain ⟨a,b,c,ha,hb,hc,bad⟩ := wide_readout_witness he wide
    exact bad ((board_exact F _).mpr (closed a b c ha hb hc) e he)

def branchCheck (F : Equations) (e : Eqn) (b : Bool) : Bool :=
  (board (marked F e b)).all (fun r => decide (r.vars.length ≤ 2))

def check (p : Equations × Eqn) : Bool := branchCheck p.1 p.2 false && branchCheck p.1 p.2 true

theorem branchCheck_exact (F : Equations) (e : Eqn) (b : Bool) :
    branchCheck F e b = true ↔ MajorityClosed (Fiber F e b) := by
  have narrow : branchCheck F e b = true ↔ AffineWidthTwo.Narrow (board (marked F e b)) := by
    simp [branchCheck,AffineWidthTwo.Narrow,List.all_eq_true]
  rw [narrow,board_majority_exact]
  simp only [MajorityClosed,marked_exact]

theorem check_exact (p : Equations × Eqn) :
    check p = true ↔ ∀ b, MajorityClosed (Fiber p.1 p.2 b) := by
  simp only [check,Bool.and_eq_true,branchCheck_exact]
  exact ⟨fun h b => match b with | false => h.1 | true => h.2,fun h => ⟨h false,h true⟩⟩

theorem check_reduces_to_two_names {p : Batch} {e : Eqn} (he : e ∈ p.2)
    (live : XORSAT.Satisfiable p.1) (accept : check (p.1,e) = true) :
    ∃ xs ⊆ names p, xs.length ≤ 2 ∧ check (p.1,⟨xs,false⟩) = true := by
  have closed := (check_exact (p.1,e)).mp accept
  obtain ⟨xs,scope,small,shift,agrees⟩ := small_test_equivalent he live closed
  refine ⟨xs,scope,small,(check_exact _).mpr ?_⟩
  intro b
  have same (a : Nat → Bool) :
      Fiber p.1 ⟨xs,false⟩ b a ↔ Fiber p.1 e (b + shift) a := by
    unfold Fiber
    apply and_congr_right
    intro valid
    rw [agrees a valid]
    change parity xs a = b ↔ parity xs a + shift = b + shift
    have toggle (x y c : Bool) : x = y ↔ x + c = y + c := by
      cases x <;> cases y <;> cases c <;> decide
    exact toggle _ _ _
  intro a d c ha hd hc
  exact (same _).mpr (closed (b + shift) a d c ((same _).mp ha) ((same _).mp hd) ((same _).mp hc))

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Readout.AffineSplit
