import ResidualAffineObservationRankPrivateGroupMassNative
import ResidualAffineBoundedOverlapNative

/-! Guarantee shared denial volume uniformly over all affine exterior fibres.
    Overlaps with a single distinguished denial can be credited simultaneously. -/
namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open AffineClauseVolume (Query Satisfiable Covered deny bad worlds rejected)
open AffineRelativeBasis (holds_append select)
open AffineTriangularPivots (cold)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open AffineObservationRank
open PrivateGroupMass (locked directions homogeneous_locked homogeneous_deny homogeneous_select_length
  bill charge_bounds_fibre dropGroup remainder mem_remainder)
open PrivateDirection (varies_iff_rank_lt)

set_option maxHeartbeats 2600000
set_option maxRecDepth 15000

/-- An affine subboard projects onto the entire exterior image precisely when it
    is live and restriction preserves exterior observation rank. -/
def fullProjection (F D : Equations) (exterior : List Nat) : Bool :=
  XORSAT.solve (D ++ F) && (rank (D ++ F) exterior == rank F exterior)

theorem fullProjection_exact {F D : Equations} {exterior : List Nat} :
    fullProjection F D exterior = true ↔
      XORSAT.Satisfiable (D ++ F) ∧
      ∀ a : Assignment, F.Holds a → ∃ b : Assignment, (D ++ F).Holds b ∧
        ∀ v ∈ exterior, b v = a v := by
  let chosen := cutBasis (D ++ F) exterior
  have subset : chosen ⊆ exterior := fun _ hv =>
    List.mem_dedup.mp ((cutBasis_sublist (D ++ F) exterior).subset hv)
  constructor
  · intro answer
    obtain ⟨live,eq⟩ := Bool.and_eq_true_iff.mp answer
    have narrow := (XORSAT.solve_eq_true_iff _).mp live
    have reads := cutBasis_realizes narrow exterior
    have saved := narrow
    obtain ⟨p,hp⟩ := saved
    have broad : XORSAT.Satisfiable F := ⟨p,((holds_append ..).mp hp).2⟩
    have rankChosen : rank F chosen = rank F exterior := by
      have lower : chosen.length ≤ rank F chosen :=
        free_length_le_rank (cutBasis_nodup ..) (fun _ h => h)
          (fun a => by obtain ⟨b,bb,r⟩ := reads a; exact ⟨b,((holds_append ..).mp bb).2,r⟩)
      exact Nat.le_antisymm (rank_mono_scope F broad subset)
        ((Nat.le_of_eq (beq_iff_eq.mp eq).symm).trans lower)
    refine ⟨narrow,fun a ha => ?_⟩
    obtain ⟨b,hb,same⟩ := reads a
    refine ⟨b,hb,fun v hv => ?_⟩
    by_contra different
    have witness : PrivateDirection.Varies F exterior chosen :=
      ⟨b,a,((holds_append ..).mp hb).2,ha,same,v,hv,different⟩
    exact (Nat.lt_irrefl _ (rankChosen ▸ (varies_iff_rank_lt broad subset).mp witness))
  · rintro ⟨narrow,all⟩
    have saved := narrow
    obtain ⟨p,hp⟩ := saved
    have broad : XORSAT.Satisfiable F := ⟨p,((holds_append ..).mp hp).2⟩
    have small : rank (D ++ F) exterior ≤ rank F exterior :=
      cutBasis_minimal narrow exterior (cutBasis F exterior)
        (fun a b ha hb => cutBasis_determines (cut := exterior)
          ((holds_append ..).mp ha).2 ((holds_append ..).mp hb).2)
    have big : rank F exterior ≤ rank (D ++ F) exterior := by
      apply free_length_le_rank (cutBasis_nodup F exterior)
        (fun _ hv => List.mem_dedup.mp ((cutBasis_sublist F exterior).subset hv))
      intro want
      obtain ⟨a,ha,same⟩ := cutBasis_realizes broad exterior want
      obtain ⟨b,hb,agree⟩ := all a ha
      exact ⟨b,hb,fun v hv =>
        (agree v (List.mem_dedup.mp ((cutBasis_sublist F exterior).subset hv))).trans (same v hv)⟩
    exact Bool.and_eq_true_iff.mpr ⟨(XORSAT.solve_eq_true_iff _).mpr narrow,
      beq_iff_eq.mpr (Nat.le_antisymm small big)⟩

theorem fullProjection_locks {F D : Equations} {exterior : List Nat} {a : Assignment}
    (all : fullProjection F D exterior = true) (ha : F.Holds a) :
    XORSAT.Satisfiable (D ++ locked F exterior a) := by
  obtain ⟨b,holds,reads⟩ := (fullProjection_exact.mp all).2 a ha
  obtain ⟨rules,base⟩ := (holds_append ..).mp holds
  exact ⟨b,(holds_append ..).mpr
    ⟨rules,(PrivateGroupMass.locked_exact F exterior a b).mpr ⟨base,reads⟩⟩⟩

def credit (width : Nat) (F : Equations) (exterior : List Nat) (hub c : Clause Nat) : Nat :=
  if hub != c && fullProjection F (deny (hub ++ c)) exterior then
    PrivateGroupMass.charge (2*width) (directions F exterior) (hub ++ c)
  else 0

def star (width : Nat) (F : Equations) (exterior : List Nat) (g : CNF Nat) (hub : Clause Nat) : Nat :=
  (g.map (credit width F exterior hub)).sum

theorem credit_self (width : Nat) (F : Equations) (exterior : List Nat) (hub : Clause Nat) :
    credit width F exterior hub hub = 0 := by simp [credit]

private theorem eval_append (a : Assignment) (c d : Clause Nat) :
    (c ++ d).eval a = (c.eval a || d.eval a) := by
  induction c with
  | nil => simp
  | cons v vs ih => simp only [List.cons_append,Clause.eval_cons,ih,Bool.or_assoc]

theorem joint_bad (s : Finset Nat) (F : Equations) (c d : Clause Nat) :
    bad s F (c ++ d) = bad s F c ∩ bad s F d := by
  classical
  ext b
  simp only [bad,Finset.mem_filter,Finset.mem_inter,eval_append,Bool.or_eq_false_iff]
  tauto

theorem live_charge {width : Nat} {F : Equations} {exterior : List Nat} {a : Assignment}
    {c : Clause Nat} {s : Finset Nat} (base : Covered s (locked F exterior a))
    (names : Covered s (deny c)) (small : c.length ≤ width)
    (live : XORSAT.Satisfiable (deny c ++ locked F exterior a)) :
    PrivateGroupMass.charge width (directions F exterior) c * (worlds s (locked F exterior a)).card =
      2^width * (bad s (locked F exterior a) c).card := by
  have product := SmallCoverage.mass_exact (budget := width) base names
    (show (deny c).length ≤ width from by simpa [deny] using small)
  have eq := homogeneous_select_length live
  rw [homogeneous_locked,homogeneous_deny] at eq
  rw [DenialRank.bad_eq_worlds]
  simpa [SmallCoverage.mass,SmallCoverage.scale,(XORSAT.solve_eq_true_iff _).mpr live,PrivateGroupMass.charge,eq]
    using product

theorem credit_bound {width : Nat} {F : Equations} {exterior : List Nat} {a : Assignment}
    {s : Finset Nat} {hub c : Clause Nat} (ha : F.Holds a)
    (base : Covered s (locked F exterior a)) (names : Covered s (deny (hub ++ c)))
    (small : (hub ++ c).length ≤ 2*width) :
    credit width F exterior hub c * (worlds s (locked F exterior a)).card ≤
      2^(2*width) * (bad s (locked F exterior a) hub ∩ bad s (locked F exterior a) c).card := by
  by_cases good : (hub != c && fullProjection F (deny (hub ++ c)) exterior) = true
  · have live := fullProjection_locks (Bool.and_eq_true_iff.mp good).2 ha
    rw [credit,ite_eq_left good,live_charge base names small live,joint_bad]
  · simp [credit,good]

private theorem rejected_perm {s : Finset Nat} {H : Equations} {f g : CNF Nat} (eq : f.Perm g) :
    rejected s H f = rejected s H g := by
  classical
  ext x
  have yes : f.eval (AffineClauseVolume.extend s x) = true ↔
      g.eval (AffineClauseVolume.extend s x) = true := by
    simp only [CNF.eval_eq_true_iff,eq.mem_iff]
  have eval := Bool.eq_iff_iff.mpr yes
  simp [rejected,eval]

private theorem hub_budget {width : Nat} {F : Equations} {exterior : List Nat} {a : Assignment}
    {s : Finset Nat} {hub : Clause Nat} {tail : CNF Nat}
    (ha : F.Holds a) (base : Covered s (locked F exterior a))
    (names : ∀ c ∈ hub::tail, Covered s (deny c)) (small : ∀ c ∈ hub::tail, c.length ≤ width) :
    2^(2*width) * (rejected s (locked F exterior a) (hub::tail)).card +
      star width F exterior tail hub * (worlds s (locked F exterior a)).card ≤
      bill (2*width) (directions F exterior) (hub::tail) * (worlds s (locked F exterior a)).card := by
  classical
  let H := locked F exterior a
  let N := (worlds s H).card
  let M := 2^(2*width)
  have cost (c : Clause Nat) (hc : c ∈ hub::tail) :
      M * (bad s H c).card ≤ PrivateGroupMass.charge (2*width) (directions F exterior) c * N :=
    charge_bounds_fibre base (names c hc) (by have le := small c hc; omega)
  induction tail with
  | nil =>
    have here := cost hub List.mem_cons_self
    rw [DenialRank.rejected_cons]
    simpa [star,bill,rejected,H,M,N] using here
  | cons c cs ih =>
    have onTail (r : Clause Nat) (hr : r ∈ hub::cs) : r ∈ hub::c::cs := by
      rcases List.mem_cons.mp hr with h | h
      · exact h.symm ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have pending := ih (fun r hr => names r (onTail r hr)) (fun r hr => small r (onTail r hr))
      (fun r hr => cost r (onTail r hr))
    have here := cost c (by simp)
    have pairs : Covered s (deny (hub ++ c)) := by
      unfold deny
      rw [List.map_append]
      exact DenialRank.covered_append (names hub List.mem_cons_self) (names c (by simp))
    have widthTwo : (hub ++ c).length ≤ 2*width := by
      rw [List.length_append]
      have h := small hub List.mem_cons_self
      have d := small c (by simp)
      omega
    have creditValue : credit width F exterior hub c * N ≤
        M * (bad s H hub ∩ bad s H c).card :=
      credit_bound ha base pairs widthTwo
    have split : rejected s H (hub::c::cs) = rejected s H (hub::cs) ∪ bad s H c := by
      rw [DenialRank.rejected_cons,DenialRank.rejected_cons,DenialRank.rejected_cons]
      ac_rfl
    have signed : M * (rejected s H (hub::c::cs)).card + credit width F exterior hub c * N ≤
        M * (rejected s H (hub::cs)).card + M * (bad s H c).card := by
      have inc : bad s H hub ∩ bad s H c ⊆ rejected s H (hub::cs) ∩ bad s H c := by
        rw [DenialRank.rejected_cons]
        intro b hb
        obtain ⟨here,leaf⟩ := Finset.mem_inter.mp hb
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ here,leaf⟩
      have double := Nat.mul_le_mul_left M (Finset.card_le_card inc)
      have count := congrArg (M * ·)
        (Finset.card_union_add_card_inter (rejected s H (hub::cs)) (bad s H c))
      rw [← split,Nat.mul_add,Nat.mul_add] at count
      omega
    change M * (rejected s H (hub::c::cs)).card + star width F exterior (c::cs) hub * N ≤
      bill (2*width) (directions F exterior) (hub::c::cs) * N
    change M * (rejected s H (hub::cs)).card + star width F exterior cs hub * N ≤
      bill (2*width) (directions F exterior) (hub::cs) * N at pending
    simp only [star,bill,List.map_cons,List.sum_cons,Nat.add_mul] at pending ⊢
    omega

/-- A star's overlaps can all be credited, including on worlds rejected by
    three or more clauses. Only the distinguished denial is subtracted from each leaf. -/
theorem star_bound_fibre {width : Nat} {F : Equations} {exterior : List Nat} {a : Assignment}
    {s : Finset Nat} {hub : Clause Nat} {g : CNF Nat} (ha : F.Holds a)
    (base : Covered s (locked F exterior a)) (head : hub ∈ g)
    (names : ∀ c ∈ g, Covered s (deny c)) (small : ∀ c ∈ g, c.length ≤ width) :
    2^(2*width) * (rejected s (locked F exterior a) g).card +
      star width F exterior g hub * (worlds s (locked F exterior a)).card ≤
      bill (2*width) (directions F exterior) g * (worlds s (locked F exterior a)).card := by
  let tail := g.erase hub
  have gather : g.Perm (hub::tail) := List.perm_cons_erase head
  have both := hub_budget ha base
    (fun c hc => names c (gather.mem_iff.mpr hc))
    (fun c hc => small c (gather.mem_iff.mpr hc))
  have rejects := rejected_perm (s := s) (H := locked F exterior a) gather
  have costs : bill (2*width) (directions F exterior) g =
      bill (2*width) (directions F exterior) (hub::tail) :=
    (gather.map _).sum_eq
  have overlap : star width F exterior g hub = star width F exterior tail hub := by
    have eq := (gather.map (credit width F exterior hub)).sum_eq
    simpa [star,credit_self] using eq
  rw [rejects,costs,overlap]
  exact both

theorem repair_of_star {width : Nat} {F : Equations} {exterior : List Nat} {a : Assignment}
    {hub : Clause Nat} {g : CNF Nat} (ha : F.Holds a) (head : hub ∈ g)
    (small : ∀ c ∈ g, c.length ≤ width)
    (room : bill (2*width) (directions F exterior) g <
      2^(2*width) + star width F exterior g hub) :
    ∃ b : Assignment, F.Holds b ∧ g.eval b = true ∧ ∀ v ∈ exterior, b v = a v := by
  let H := locked F exterior a
  let s := AffineClauseVolume.scopeOf (H,g)
  have base : Covered s H := AffineClauseVolume.eqnsScope (H,g)
  have names (c : Clause Nat) (hc : c ∈ g) : Covered s (deny c) := by
    intro e he v hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp he
    have eq : v = l.1 := List.mem_singleton.mp hv
    subst v
    exact AffineClauseVolume.cnfScope (H,g) c hc l hl
  have live : XORSAT.Satisfiable H :=
    ⟨a,(PrivateGroupMass.locked_exact F exterior a a).mpr ⟨ha,fun _ _ => rfl⟩⟩
  have positive := Finset.card_pos.mpr ((AffineClauseVolume.nonempty_worlds base).mpr live)
  have bound := star_bound_fibre ha base head names small
  have strict := bound.trans_lt (Nat.mul_lt_mul_of_pos_right room positive)
  rw [Nat.add_mul] at strict
  have rejected' : (rejected s H g).card < (worlds s H).card :=
    Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right strict)
  obtain ⟨b,hb,yes⟩ := (AffineClauseVolume.rejected_lt_worlds (H,g)).mp rejected'
  obtain ⟨board,same⟩ := (PrivateGroupMass.locked_exact F exterior a b).mp hb
  exact ⟨b,board,yes,same⟩

def test (width : Nat) (F : Equations) (exterior : List Nat) (g : CNF Nat) : Bool :=
  let mass := bill (2*width) (directions F exterior) g
  g.any fun hub => decide (mass < 2^(2*width) + star width F exterior g hub)

def eligible (width : Nat) (q : Query) (g : CNF Nat) : Bool :=
  (g.all fun c => decide (c.length ≤ width)) &&
    test width q.1 (remainder q.2 g).distinctVars g

theorem eligible_exact {width : Nat} {q : Query} {g : CNF Nat} (hit : eligible width q g = true) :
    Satisfiable (dropGroup q g) ↔ Satisfiable q := by
  have ready := Bool.and_eq_true_iff.mp hit
  obtain ⟨hub,used,room⟩ := List.any_eq_true.mp ready.2
  have widths : ∀ c ∈ g, c.length ≤ width :=
    fun c hc => of_decide_eq_true (List.all_eq_true.mp ready.1 c hc)
  constructor
  · rintro ⟨a,ha,old⟩
    obtain ⟨b,hb,group,same⟩ := repair_of_star (exterior := (remainder q.2 g).distinctVars)
      ha used widths (of_decide_eq_true room)
    refine ⟨b,hb,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro c hc
    by_cases belongs : c ∈ g
    · exact (CNF.eval_eq_true_iff ..).mp group c belongs
    · have inside := mem_remainder.mpr ⟨hc,belongs⟩
      have sameClause : c.eval b = c.eval a := Clause.eval_congr fun l hl =>
        same l.1 (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨c,inside,l.2,hl⟩))
      exact sameClause.trans ((CNF.eval_eq_true_iff ..).mp old _ inside)
  · rintro ⟨a,ha,body⟩
    exact ⟨a,ha,(CNF.eval_eq_true_iff ..).mpr fun c hc =>
      (CNF.eval_eq_true_iff ..).mp body c (mem_remainder.mp hc).1⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupOverlap

