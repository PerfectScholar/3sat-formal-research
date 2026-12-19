import ResidualHornSharedProductFactoredTransversalTriangleProjectionSourceNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support
  (Pins read read_poly)

set_option maxRecDepth 19000
set_option maxHeartbeats 3600000
attribute [local irreducible] ComputableInPolyTime

def clearBit (ns : List Nat) (ps : Pins) : Bool := ns.all fun u => !read ps u

def choose (b : Buckets) (ps : Pins) : Option Nat :=
  if clearBit b.1 ps then some 0
  else if clearBit b.2.1 ps then some 1
  else if clearBit b.2.2 ps then some 2 else none

def patch (i j : Nat) (ps : Pins) : Pins :=
  [(slot i 0,j == 0),(slot i 1,j == 1),(slot i 2,j == 2)] ++ ps

def replay (i : Nat) (b : Buckets) (ps : Pins) : Option Pins :=
  (choose b ps).map fun j => patch i j ps

theorem clear_bit_exact (ns : List Nat) (ps : Pins) :
    clearBit ns ps = true ↔ Clear ns (read ps) := by
  simp [clearBit,Clear,List.all_eq_true]

theorem choose_exists (b : Buckets) (ps : Pins) :
    (choose b ps).isSome = true ↔ Allows b (read ps) := by
  unfold Allows
  rw [← clear_bit_exact,← clear_bit_exact,← clear_bit_exact]
  by_cases x : clearBit b.1 ps = true <;> by_cases y : clearBit b.2.1 ps = true <;>
    by_cases z : clearBit b.2.2 ps = true <;> simp [choose,x,y,z]

theorem choose_hit {g : Fans.Graph} {i j : Nat} {ps : Pins}
    (hit : choose (buckets g i) ps = some j) : j < 3 ∧ Clear (neighbours g i j) (read ps) := by
  unfold choose at hit
  split at hit
  · rename_i on
    obtain rfl := Option.some.inj hit
    exact ⟨by decide,(clear_bit_exact ..).mp on⟩
  · split at hit
    · rename_i on
      obtain rfl := Option.some.inj hit
      exact ⟨by decide,(clear_bit_exact ..).mp on⟩
    · split at hit
      · rename_i on
        obtain rfl := Option.some.inj hit
        exact ⟨by decide,(clear_bit_exact ..).mp on⟩
      · contradiction

theorem patch_reads {i j : Nat} (small : j < 3) (ps : Pins) (v : Nat) :
    read (patch i j ps) v = install i j (read ps) v := by
  unfold AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support.read
  by_cases exterior : v/3 ≠ i
  · have differs (k : Nat) (hk : k < 3) : slot i k ≠ v :=
      fun eq => exterior ((congrArg (· / 3) eq).symm.trans (Fans.slot_block i hk))
    simp [patch,install,(Fans.outside_exact ..).mpr exterior.symm,
      differs 0 (by decide),differs 1 (by decide),differs 2 (by decide)]
  · have h : v/3 = i := by omega
    have tv : v = slot i 0 ∨ v = slot i 1 ∨ v = slot i 2 := by dsimp [slot]; omega
    have tj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases tv with rfl | rfl | rfl <;> rcases tj with rfl | rfl | rfl <;>
      simp [patch,install,Fans.outside,slot,beq_iff_eq]

theorem replay_exact {f : CNF Nat} {g : Fans.Graph} {i : Nat} {ps ws : Pins}
    (shape : Fans.Shaped f g) (on : Holds (build ((f,g),i)) (read ps))
    (hit : replay i (buckets g i) ps = some ws) :
    AgreesExterior i (read ws) (read ps) ∧ (edgeRows g).eval (read ws) = true ∧ (board f).Holds (read ws) := by
  cases selected : choose (buckets g i) ps with
  | none => simp [replay,selected] at hit
  | some j =>
    have eq : patch i j ps = ws := by simpa [replay,selected] using hit
    subst ws
    obtain ⟨small,clear⟩ := choose_hit selected
    have reads : read (patch i j ps) = install i j (read ps) := funext (patch_reads small ps)
    rw [reads]
    exact ⟨install_agrees i j (read ps),install_models shape small clear on.1 on.2.1⟩

theorem source_replay_exact {f : CNF Nat} {i : Nat} {ps ws : Pins}
    (live : i < f.length+1) (on : Holds (buildFromSource (f,i)) (read ps))
    (hit : replay i (sourceBuckets f i) ps = some ws) :
    AgreesExterior i (read ws) (read ps) ∧ (encode f).1.eval (read ws) = true ∧ (board f).Holds (read ws) := by
  have bits (j : Nat) (hj : j < 3) :
      clearBit (sourceNeighbours f i j) ps = clearBit (neighbours (graph f) i j) ps := by
    apply Bool.eq_iff_iff.mpr
    rw [clear_bit_exact,clear_bit_exact]
    simp only [Clear,source_neighbour_mem live hj]
  have same : choose (sourceBuckets f i) ps = choose (buckets (graph f) i) ps := by
    simp only [choose,sourceBuckets,buckets,bits 0 (by decide),bits 1 (by decide),bits 2 (by decide)]
    rfl
  have result : replay i (buckets (graph f) i) ps = some ws := by
    simpa only [replay,same] using hit
  exact replay_exact (f := f) (g := graph f) (i := i)
    (graph_shaped f) ((direct_holds live (read ps)).mp on) result

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := BatchBinary.encRow
private abbrev Ns := encList N
private abbrev Bd := encPair Ns (encPair Ns Ns)
private abbrev H := encPair Bd P
private abbrev R := encPair N H

theorem clear_bit_poly :
    ComputableInPolyTime (fun q : List Nat × Pins => clearBit q.1 q.2) (encPair Ns P) B := by
  let q := encPair Ns P
  exact allWithInput (test := fun (p : List Nat × Pins) u => !read p.2 u) (fst Ns P)
    (bool_not.comp (read_poly.comp ((fst q N).snd'.prod (snd q N))))

theorem choose_poly : ComputableInPolyTime (fun q : Buckets × Pins => choose q.1 q.2) H (encOption N) := by
  let b := fst Bd P
  let p := snd Bd P
  let one := clear_bit_poly.comp (b.fst'.prod p)
  let two := clear_bit_poly.comp (b.snd'.fst'.prod p)
  let three := clear_bit_poly.comp (b.snd'.snd'.prod p)
  exact one.ite (const (some 0)) (two.ite (const (some 1)) (three.ite (const (some 2)) (const none)))

private theorem patch_poly :
    ComputableInPolyTime (fun p : (Nat × Nat) × Pins => patch p.1.1 p.1.2 p.2)
      (encPair (encPair N N) P) P := by
  let p := fst (encPair N N) P
  let pin (k : Nat) := ((slot_binary_poly k).comp p.fst').prod (beq p.snd' (const k))
  exact cons' (pin 0) (cons' (pin 1) (cons' (pin 2) (snd (encPair N N) P)))

theorem replay_poly :
    ComputableInPolyTime (fun p : Nat × (Buckets × Pins) => replay p.1 p.2.1 p.2.2) R (encOption P) := by
  let q := fst R N
  let j := snd R N
  exact optionMapWithInput (f := fun (p : Nat × (Buckets × Pins)) j => patch p.1 j p.2.2)
    (choose_poly.comp (snd N H)) (patch_poly.comp ((q.fst'.prod j).prod q.snd'.snd'))

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.Projection
