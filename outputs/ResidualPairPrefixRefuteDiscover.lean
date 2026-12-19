import ResidualPairPrefixRefuteNative

namespace CanonicalResidual.PairPrefixRefute

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 780000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev P := encPair N N

def addIfReady (d : Nat) (f : CNF Nat) (kept : Picks) (p : Nat × Nat) : Picks :=
  if batchReady d f (p::kept) then p::kept else kept

def discover (d : Nat) (f : CNF Nat) : Picks :=
  (PairUniversalErase.pairs f).foldl (addIfReady d f) []

def reduce (d : Nat) (f : CNF Nat) : CNF Nat := retained f (discover d f)

theorem add_ready (d : Nat) (f : CNF Nat) (kept : Picks) (p : Nat × Nat)
    (prior : batchReady d f kept = true) :
    batchReady d f (addIfReady d f kept p) = true := by
  unfold addIfReady
  split
  · assumption
  · exact prior

theorem discover_ready (d : Nat) (f : CNF Nat) : batchReady d f (discover d f) = true := by
  have folds (ps kept : Picks) (ready : batchReady d f kept = true) :
      batchReady d f (ps.foldl (addIfReady d f) kept) = true := by
    induction ps generalizing kept with
    | nil => exact ready
    | cons p ps ih => exact ih _ (add_ready d f kept p ready)
  exact folds _ _ rfl

theorem reduce_sublist (d : Nat) (f : CNF Nat) : (reduce d f).Sublist f :=
  UniformAutarky.erase_sublist _ _

theorem reduce_lifts (d : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (reduce d f).eval a = true ↔
      ∃ b : Nat → Bool, f.eval b = true ∧ ∀ v, v ∉ scope (discover d f) → b v = a v :=
  retained_exact (discover_ready d f) a

theorem reduce_sat (d : Nat) (f : CNF Nat) : (reduce d f).Satisfiable ↔ f.Satisfiable := by
  have same : batch d f (discover d f) = reduce d f := by simp [batch,reduce,discover_ready]
  simpa only [same] using batch_sat d f (discover d f)

private theorem add_poly (d : Nat) : ComputableInPolyTime
    (fun q : (CNF Nat × Picks) × (Nat × Nat) => addIfReady d q.1.1 q.1.2 q.2)
    (encPair encBatch P) encPicks := by
  let pair := snd encBatch P
  let state := (fst encBatch P).snd'
  let added := cons' pair state
  let good := (batchReady_poly d).comp ((fst encBatch P).fst'.prod added)
  exact good.ite added state

private theorem add_growth (d : Nat) (f : CNF Nat) (kept : Picks) (p : Nat × Nat) :
    (encPicks (addIfReady d f kept p)).length ≤ (encPicks kept).length + (2 * (P p).length + 1) := by
  unfold addIfReady
  split
  · change ((encList P) (p::kept)).length ≤ ((encList P) kept).length + (2 * (P p).length + 1)
    simp only [encList_cons,List.length_append,length_frame]
    omega
  · omega

theorem discover_poly (d : Nat) : ComputableInPolyTime (discover d) C encPicks := by
  let next := (add_poly d).comp
    ((((fst encBatch P).fst').prod (fst encBatch P).snd').prod (snd encBatch P))
  have picks := PairUniversalErase.pairs_poly
  unfold discover
  refine foldlWithInput_of_bounded_growth (encA := P) (encL := encPicks) (encB := encPicks)
    (list := PairUniversalErase.pairs) (step := addIfReady d)
    (growth := fun f : CNF Nat => 2 * (encPicks (PairUniversalErase.pairs f)).length + 1) (const [])
    ⟨picks,next,inferInstance,inferInstance⟩
    ⟨((PolyBounded.const 2).mul picks.polyBounded_length).add (.const 1),?_⟩
  intro f kept p used
  have size : (P p).length ≤ (encPicks (PairUniversalErase.pairs f)).length :=
    length_le_encList_of_mem P used
  exact (add_growth d f kept p).trans (by omega)

attribute [local irreducible] retained discover in
theorem reduce_poly (d : Nat) : ComputableInPolyTime (reduce d) C C := by
  unfold reduce
  exact retained_poly.comp ((id' (encIn := C)).prod (discover_poly d))

end CanonicalResidual.PairPrefixRefute
