import ResidualAffineCoverClosureGreatest

namespace CanonicalResidual.PhaseJoin.AffineCoverClosure

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineCoverLeaf (Query)
open AffineCoverEnvelope (Hits Band envelope envelope_contains envelope_least interior blockNeg_sound)
open AffineRelativeBasis (holds_append select select_cap_iff)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (implies implies_exact)

set_option maxRecDepth 13000
set_option maxHeartbeats 6200000

abbrev Prepared := Equations × Query

def prepare (q : Query) : Prepared :=
  let h := envelope q
  (h,close (h,q.2))

def compress (q : Query) : Option Band :=
  let p := prepare q
  if p.2.2.isEmpty then some (p.1,p.2.1) else none

theorem compress_exact {q : Query} {b : Band} (hit : compress q = some b) (a : Assignment) :
    Hits q a ↔ b.1.Holds a ∧ ¬ b.2.Holds a := by
  simp only [compress] at hit
  split at hit
  · rename_i done
    have eq : ((prepare q).1,(prepare q).2.1) = b := Option.some.inj hit
    subst b
    have vacant : (prepare q).2.2 = [] := List.isEmpty_iff.mp done
    have same := close_exact (envelope q,q.2) a
    change Holds (prepare q).2 a ↔ Holds (envelope q,q.2) a at same
    have emptyHolds : Holds (prepare q).2 a ↔ (prepare q).2.1.Holds a := by simp [Holds,vacant]
    have models : (prepare q).2.1.Holds a ↔ Holds (envelope q,q.2) a := emptyHolds.symm.trans same
    change Hits q a ↔ (envelope q).Holds a ∧ ¬ (prepare q).2.1.Holds a
    rw [models]
    constructor
    · intro h
      exact ⟨envelope_contains h,fun ⟨_,all⟩ => by
        obtain ⟨_,d,used,on⟩ := h
        exact all d used on⟩
    · rintro ⟨outer,excluded⟩
      refine ⟨envelope_least (fun _ h => h.1) _ outer,?_⟩
      by_contra clear
      push Not at clear
      exact excluded ⟨outer,clear⟩
  · contradiction

theorem close_inside_first_cut (q : Query) :
    Within (prepare q).2.1 (AffineCoverEnvelope.candidate q).2 := by
  let h := envelope q
  let initial : Query := (h,q.2)
  intro a on
  have narrowed : (close initial).1.Holds a := on
  have inside : h.Holds a := (round_invariants initial q.2.length).1 a narrowed
  apply (holds_append ..).mpr
  refine ⟨inside,?_⟩
  intro e he
  obtain ⟨d,used,source⟩ := List.mem_flatMap.mp he
  have thin : (select h d).length ≤ 1 := by
    cases hRows : select h d with
    | nil => simp
    | cons row now =>
      cases now with
      | nil => simp
      | cons late rest =>
        exfalso
        have rows : select (envelope q) d = row :: late :: rest := hRows
        have nil : AffineCoverEnvelope.blockNeg (envelope q) d = [] := by
          rw [AffineCoverEnvelope.blockNeg,rows]
        exact List.not_mem_nil (nil ▸ source)
  have avoids : ¬ d.Holds a := by
    intro hit
    have there : XORSAT.Satisfiable (d ++ h) := ⟨a,(holds_append ..).mpr ⟨hit,inside⟩⟩
    have final : XORSAT.Satisfiable (d ++ (close initial).1) := ⟨a,(holds_append ..).mpr ⟨hit,narrowed⟩⟩
    obtain ⟨rows,size,pres⟩ := (select_cap_iff h d 1 there).mp thin
    have rank : (select (close initial).1 d).length ≤ 1 :=
      (select_cap_iff (close initial).1 d 1 final).mpr
        ⟨rows,size,fun a later => pres a ((round_invariants initial q.2.length).1 a later)⟩
    have high := close_stable initial d used final
    omega
  exact blockNeg_sound inside avoids e source

theorem retains_first_cut {q : Query} {b : Band} (old : AffineCoverEnvelope.compress q = some b) :
    ∃ next,compress q = some next := by
  have eq : AffineCoverEnvelope.candidate q = b := by
    simp only [AffineCoverEnvelope.compress] at old
    split at old
    · contradiction
    · exact Option.some.inj old
  have exhausted : (prepare q).2.2 = [] := by
    by_contra notEmpty
    obtain ⟨d,used⟩ := List.exists_mem_of_ne_nil _ notEmpty
    have hc : d ∈ (close (envelope q,q.2)).2 := used
    obtain ⟨a,live⟩ := (close_residual _ hc).1
    obtain ⟨blocked,inside⟩ := (holds_append ..).mp live
    have base : b.2.Holds a := by rw [← eq]; exact close_inside_first_cut q a inside
    have outer := (AffineCoverEnvelope.compress_inherits old a).1 base
    have hitSource : Hits q a :=
      ⟨(AffineCoverEnvelope.compress_inherits old a).2 outer,d,
        (round_invariants (envelope q,q.2) q.2.length).2.1.subset hc,blocked⟩
    exact ((AffineCoverEnvelope.compress_exact old a).mp hitSource).2 base
  exact ⟨((prepare q).1,(prepare q).2.1),by simp [compress,exhausted]⟩

def test (p : Equations × Prepared) : Option Bool :=
  if implies (p.1,p.2.1) then AffineCoverLeaf.run p.2.2 else some true

def run (q : Query) : Option Bool := test (q.1,prepare q)

theorem run_exact {q : Query} {out : Bool} (hit : run q = some out) :
    out = true ↔ AffineCoverLeaf.SAT q := by
  let h := envelope q
  have split : AffineCoverLeaf.SAT q ↔
      (∃ a : Assignment,q.1.Holds a ∧ ¬ h.Holds a) ∨ AffineCoverLeaf.SAT (prepare q).2 := by
    constructor
    · rintro ⟨a,base,good⟩
      by_cases hModel : h.Holds a
      · exact Or.inr ⟨a,(close_exact (h,q.2) a).mpr ⟨hModel,good⟩⟩
      · exact Or.inl ⟨a,base,hModel⟩
    · rintro (⟨a,base,outside⟩ | ⟨a,later⟩)
      · exact ⟨a,base,fun d hd h => outside (envelope_contains ⟨base,d,hd,h⟩)⟩
      · obtain ⟨source,avoids⟩ := (close_exact (h,q.2) a).mp later
        exact ⟨a,envelope_least (fun _ ha => ha.1) _ source,avoids⟩
  by_cases follow : implies (q.1,h) = true
  · have noOutside : ¬ ∃ a : Assignment,q.1.Holds a ∧ ¬ h.Holds a := by
      rintro ⟨a,base,off⟩
      exact off ((implies_exact ..).mp follow a base)
    have result : AffineCoverLeaf.run (prepare q).2 = some out := by simpa [run,test,prepare,h,follow] using hit
    rw [split,or_iff_right noOutside]
    exact AffineCoverLeaf.run_exact result
  · have eq : true = out := by simpa [run,test,prepare,h,follow] using hit
    have outside : ∃ a : Assignment,q.1.Holds a ∧ ¬ h.Holds a := by
      classical
      simpa only [ne_eq,implies_exact,not_forall,exists_prop] using follow
    rw [← eq]
    exact ⟨fun _ => split.mpr (Or.inl outside),fun _ => rfl⟩

private abbrev familyEncode := CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode

def runCNF (f : CNF Nat) : Option Bool :=
  if EUThreeSAT.syntaxCheck f then run ([],familyEncode f) else none

theorem runCNF_exact {f : CNF Nat} {out : Bool} (hit : runCNF f = some out) :
    out = true ↔ f ∈ EUThreeSAT := by
  unfold runCNF at hit
  split at hit
  · rename_i well
    have shape := (EUThreeSAT.syntaxCheck_iff f).mp well
    have plain : AffineCoverLeaf.SAT ([],familyEncode f) ↔
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat (familyEncode f) := by
      simp [AffineCoverLeaf.SAT,CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Sat,
        CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.Avoids,AffineSystem.Holds]
    exact (run_exact hit).trans (plain.trans
      ((CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family.encode_sat shape).trans
        (and_iff_right shape).symm))
  · contradiction

end CanonicalResidual.PhaseJoin.AffineCoverClosure

