import ResidualAffinePhaseMaskSharedCoverMass

/-! Exact counting on a single packet, using the same intersection table at every target. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineClauseVolume (Covered deny deny_exact worlds mem_worlds nonempty_worlds extend)
open AffineRelativeBasis (holds_append)

abbrev Counter := (Store × CNF Nat) × CNF Nat

/-- The chosen kept is stored in reverse order. -/
def residual : Nat → Counter → Nat
  | 0, (p,_) => lookup (p.1,p.2.reverse)
  | _+1, (p,[]) => lookup (p.1,p.2.reverse)
  | k+1, (p,c::cs) =>
    if lookup (p.1,p.2.reverse) == 0 then 0
    else residual k (p,cs) - residual k ((p.1,c::p.2),cs)

theorem residual_replays {q : Query} {cap fuel : Nat} {kept todo : CNF Nat}
    (listed : (kept ++ todo) ⊆ q.2) (fits : kept.length + todo.length ≤ cap) :
    residual fuel ((buildCore cap q,kept),todo) =
      SmallCoverage.remaining (budget cap q.2.eraseDups) fuel ((q.1,kept.flatMap deny),todo) := by
  induction fuel generalizing kept todo with
  | zero =>
    have hit := lookup_exact (q := q) (g := kept.reverse)
      (fun _ hc => listed (List.mem_append_left _ (List.mem_reverse.mp hc))) (by simpa using Nat.le_trans (Nat.le_add_right _ _) fits)
    simpa [residual,SmallCoverage.remaining,score,system] using hit
  | succ fuel ih =>
    have cur : lookup (buildCore cap q,kept.reverse) =
        SmallCoverage.mass (budget cap q.2.eraseDups) (q.1,kept.flatMap deny) := by
      have hit := lookup_exact (q := q) (g := kept.reverse)
        (fun _ hc => listed (List.mem_append_left _ (List.mem_reverse.mp hc))) (by simpa using Nat.le_trans (Nat.le_add_right _ _) fits)
      simpa [score,system] using hit
    cases todo with
    | nil => simpa only [residual,SmallCoverage.remaining] using cur
    | cons c cs =>
      have subTail : (kept ++ cs) ⊆ q.2 := fun r hr => listed
        (by simp only [List.mem_append,List.mem_cons] at hr ⊢; tauto)
      have subKeep : ((c::kept) ++ cs) ⊆ q.2 := fun r hr => listed
        (by simp only [List.mem_append,List.mem_cons] at hr ⊢; tauto)
      have tailSize : kept.length + cs.length ≤ cap := by simp only [List.length_cons] at fits; omega
      have keepSize : (c::kept).length + cs.length ≤ cap := by simp only [List.length_cons] at fits ⊢; omega
      by_cases live : XORSAT.solve (kept.flatMap deny ++ q.1) = true
      · have nonzero : SmallCoverage.mass (budget cap q.2.eraseDups) (q.1,kept.flatMap deny) ≠ 0 := by
          simp [SmallCoverage.mass,live,SmallCoverage.scale]
        simp [residual,SmallCoverage.remaining,cur,live,nonzero,ih subTail tailSize,ih subKeep keepSize,List.flatMap_cons]
      · simp [residual,SmallCoverage.remaining,cur,SmallCoverage.mass,live]

def CoversTarget (F : AffineRows.Equations) (c : Row) (f : CNF Nat) : Prop :=
  ∀ a : Assignment, F.Holds a → c.eval a = false → f.eval a = false

def HasWitness (cap : Nat) (F : AffineRows.Equations) (c : Row) (f : CNF Nat) : Prop :=
  ∃ g : CNF Nat, g.length ≤ cap ∧ g ⊆ f ∧ CoversTarget F c g

theorem hasWitness_mono {F : AffineRows.Equations} {c : Row} {f g : CNF Nat} {cap : Nat} (sub : f ⊆ g) :
    HasWitness cap F c f → HasWitness cap F c g := by
  rintro ⟨p,size,used,law⟩
  exact ⟨p,size,fun _ hc => sub (used hc),law⟩

private theorem rank_budget {cap : Nat} {q : Query} {c : Row} {g : CNF Nat}
    (hc : c ∈ q.2) (sub : g ⊆ q.2) (fit : g.length ≤ cap) :
    (deny c).length + (g.map List.length).sum ≤ budget (cap+1) q.2.eraseDups := by
  have source : c::g ⊆ q.2 := fun _ seen => (List.mem_cons.mp seen).elim (fun eq => eq.symm ▸ hc) (fun h => sub h)
  have size : (c::g).length ≤ cap+1 := Nat.succ_le_succ fit
  have bound := budget_system (q := q) source size
  simpa [system,deny,List.length_flatMap,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound

theorem residual_covers {cap : Nat} {q : Query} {c : Row} {g : CNF Nat}
    (hc : c ∈ q.2) (sub : g ⊆ q.2) (fit : g.length ≤ cap) :
    residual cap ((buildCore (cap+1) q,[c]),g) = 0 ↔ CoversTarget q.1 c g := by
  classical
  have source : ([c] ++ g) ⊆ q.2 := fun _ seen => (List.mem_cons.mp seen).elim (fun eq => eq.symm ▸ hc) (fun h => sub h)
  have count : [c].length + g.length ≤ cap+1 := by simp only [List.length_cons,List.length_nil,Nat.zero_add]; omega
  have replays := residual_replays (fuel := cap) (cap := cap+1) source count
  let width := budget (cap+1) q.2.eraseDups
  have law : residual cap ((buildCore (cap+1) q,[c]),g) = SmallCoverage.remaining width cap ((q.1,deny c),g) := by
    simpa [width,List.flatMap_cons,List.flatMap_nil,List.append_nil] using replays
  rw [law]
  by_cases live : XORSAT.Satisfiable q.1
  · let e : AffineRows.Eqn := ⟨[],false⟩
    let s := (XORSAT.labels (e::q.1 ++ q.2.flatMap deny)).toFinset
    obtain ⟨base,_,seen⟩ := DenialRank.scope q.1 q.2 e
    have named (r : Row) (hr : r ∈ g) := seen r (sub hr)
    have remains : SmallCoverage.remaining width cap ((q.1,deny c),g) * (worlds s q.1).card =
        2^width * (SmallCoverage.survivors s q.1 (deny c) g).card :=
      SmallCoverage.remaining_exact base (seen c hc) named fit (rank_budget hc sub fit)
    have posBase := Finset.card_pos.mpr ((nonempty_worlds base).mpr live)
    have posScale : 0 < 2^width := by positivity
    have zero : SmallCoverage.remaining width cap ((q.1,deny c),g) = 0 ↔
        (SmallCoverage.survivors s q.1 (deny c) g).card = 0 := by
      constructor
      · intro h
        rw [h,Nat.zero_mul] at remains
        exact (Nat.mul_eq_zero.mp remains.symm).resolve_left posScale.ne'
      · intro h
        rw [h,Nat.mul_zero] at remains
        exact (Nat.mul_eq_zero.mp remains).resolve_right posBase.ne'
    rw [zero,Finset.card_eq_zero,← Finset.not_nonempty_iff_eq_empty]
    constructor
    · intro empty a on failure
      apply Bool.eq_false_iff.mpr
      intro yes
      have region : AffineSystem.Holds (deny c ++ q.1) a := (holds_append ..).mpr ⟨(deny_exact ..).mpr failure,on⟩
      have present : (fun v : ↥s => a v) ∈ SmallCoverage.survivors s q.1 (deny c) g := by
        refine Finset.mem_filter.mpr ⟨(DenialRank.read_world (DenialRank.covered_append (seen c hc) base) a).mpr region,?_⟩
        rw [SmallCoverage.scope_eval (s := s) named a]
        exact yes
      exact empty ⟨_,present⟩
    · rintro all ⟨a,ha⟩
      obtain ⟨on,model⟩ := Finset.mem_filter.mp ha
      obtain ⟨failure,base'⟩ := (holds_append ..).mp (mem_worlds.mp on)
      exact Bool.false_ne_true ((all _ base' ((deny_exact ..).mp failure)).symm.trans model)
  · have dead : XORSAT.solve (deny c ++ q.1) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨a,ha⟩ := (XORSAT.solve_eq_true_iff _).mp h
      exact live ⟨a,((holds_append ..).mp ha).2⟩
    have noMass : SmallCoverage.remaining width cap ((q.1,deny c),g) = 0 := by
      cases cap <;> cases g <;> simp [SmallCoverage.remaining,SmallCoverage.mass,dead]
    exact ⟨fun _ a on _ => (live ⟨a,on⟩).elim,fun _ => noMass⟩

def accepts (cap : Nat) (p : Store × (Row × CNF Nat)) : Bool :=
  p.1.1.contains p.2.1 && (keys cap p.2.2).any
    (fun g => residual cap ((p.1,[p.2.1]),g) == 0)

theorem accepts_exact {cap : Nat} {q : Query} {c : Row} {f : CNF Nat} (scope : f ⊆ q.2) :
    accepts cap (buildCore (cap+1) q,(c,f)) = true ↔ c ∈ q.2 ∧ HasWitness cap q.1 c f := by
  simp only [accepts,buildCore,Bool.and_eq_true,List.contains_iff_mem,List.mem_eraseDups,List.any_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨hc,g,used,zero⟩
    obtain ⟨fits,kept⟩ := keys_mem.mp used
    exact ⟨hc,g,fits,kept.subset,(residual_covers hc (fun _ hg => scope (kept.subset hg)) fits).mp zero⟩
  · rintro ⟨hc,g,fits,inPool,law⟩
    let h := ordered f.eraseDups g
    have listed : h.Sublist f := List.filter_sublist.trans (List.eraseDups_sublist _)
    have small := (ordered_length (pool := f.eraseDups) (g := g) (List.nodup_eraseDups _)).trans fits
    have reflPool (r : Row) (hr : r ∈ g) : r ∈ h :=
      ordered_mem.mpr ⟨List.mem_eraseDups.mpr (inPool hr),hr⟩
    have covers : CoversTarget q.1 c h := by
      intro a base fail
      apply Bool.eq_false_iff.mpr
      intro yes
      have full : g.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp yes r (reflPool r hr)
      exact Bool.false_ne_true ((law a base fail).symm.trans full)
    exact ⟨hc,h,keys_mem.mpr ⟨small,listed⟩,
      (residual_covers hc (fun _ hh => scope (listed.subset hh)) small).mpr covers⟩

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SharedCoverMass
