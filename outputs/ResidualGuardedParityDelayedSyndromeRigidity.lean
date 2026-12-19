import ResidualGuardedParityDelayedSyndromeReduced

/-! A semantic obstruction to descent: no nonzero period in each attainable signature set. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open Cofactor (Assignment)
open AffineRows (Equations Eqn)
open Cslib.Logic.PL

def Moves (G : Equations) (f : Factor) (s : Nat → Bool) : Prop :=
  ∀ a, Local f a → ∃ b, Local f b ∧ ∀ q ∈ G.zipIdx,
    value f.1 q.1 b = value f.1 q.1 a + s q.2

def Rigid (G : Equations) (f : Factor) : Prop :=
  ∀ s, Moves G f s → ∀ q ∈ G.zipIdx, s q.2 = false

theorem rigid_congr {G : Equations} {f g : Factor} (names : f.1 = g.1)
    (same : ∀ a, Local f a ↔ Local g a) (h : Rigid G f) : Rigid G g := by
  intro s hs q hq
  refine h s ?_ q hq
  intro a sat
  obtain ⟨b,ok,values⟩ := hs a ((same a).mp sat)
  exact ⟨b,(same b).mpr ok,by simpa only [names]⟩

theorem localShift_moves {G : Equations} {f : Factor} {s : Nat → Bool} {d : Nat → Assignment}
    (moves : Periods.localShift G f s d) : Moves G f s := by
  rintro a ⟨F,hF,sat⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hF
  have present : (F,i) ∈ f.2.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr
    (by rw [List.getElem?_eq_getElem hi,eq])
  obtain ⟨kern,values⟩ := moves _ present
  let b := Quotient.shift a (d i)
  refine ⟨b,⟨F,hF,?_⟩,?_⟩
  · intro e he
    change Periods.linear e.vars (Quotient.shift a (d i)) = e.rhs
    rw [Quotient.linear_shift,kern e he,add_zero]
    exact sat e he
  · intro q hq
    change Periods.linear (restrict f.1 q.1) (Quotient.shift a (d i)) = _
    rw [Quotient.linear_shift]
    exact congrArg (value f.1 q.1 a + ·) (values q hq)

theorem rigid_saturate (G : Equations) (fs : Body) (fixed : ∀ f ∈ fs, Rigid G f) (a : Assignment) :
    (Periods.saturate G fs).Holds a ↔ G.Holds a := by
  refine ⟨?_,Periods.saturate_relaxes G fs a⟩
  intro sat e he
  obtain ⟨s,d,guard,all⟩ := (Periods.saturate_models ..).mp sat
  obtain ⟨j,hj,which⟩ := List.mem_iff_getElem.mp he
  have hq : (e,j) ∈ G.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hj,which])
  have zero (p : Factor × Nat) (hp : p ∈ fs.zipIdx) : s p.2 j = false :=
    fixed p.1 (List.fst_mem_of_mem_zipIdx hp) (s p.2) (localShift_moves (all p hp)) _ hq
  have total : Periods.shiftSum fs 0 j s = 0 := by
    unfold Periods.shiftSum
    rw [List.map_congr_left (show ∀ p ∈ fs.zipIdx, s p.2 j = (0 : Bool) from zero)]
    simp
  have ready := guard _ hq
  rw [total,add_zero] at ready
  exact ready

private theorem simpler_rigid (G : Equations) (fs : Body) (fixed : ∀ f ∈ fs, Rigid G f) :
    ∀ f ∈ Parallels.simplify fs, Rigid G f := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact rigid_congr (f := g) rfl (fun a => (Parallels.shorten_exact g a).symm) (fixed g hg)

private theorem quotient_rigid (G : Equations) (fs : Body) (valid : Valid fs) (fixed : ∀ f ∈ fs, Rigid G f) :
    ∀ f ∈ Quotient.improveBody fs, Rigid G f := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  exact rigid_congr (Quotient.improve_names g).symm (fun a => (Quotient.improve_exact g a (valid.1 g hg)).symm)
    (fixed g hg)

private theorem within_rigid (G : Equations) (fs : Body) (fixed : ∀ f ∈ fs, Rigid G f) (a : Assignment) :
    (checkRowsWithinAlternatives G fs).Holds a ↔ G.Holds a := by
  unfold checkRowsWithinAlternatives
  dsimp only
  split
  · exact (GuardBasis.compact_exact ..).trans (rigid_saturate G fs fixed a)
  · exact GuardBasis.compact_exact ..

theorem rigid_checkRows (G : Equations) (fs : Body) (valid : Valid fs)
    (fixed : ∀ f ∈ fs, Rigid G f) (a : Assignment) : (checkRows G fs).Holds a ↔ G.Holds a := by
  have simple := simpler_rigid G fs fixed
  have quot := quotient_rigid G _ (Parallels.simplify_valid fs valid) simple
  unfold checkRows
  dsimp only
  split
  · exact within_rigid G _ simple a
  · split
    · exact within_rigid G _ quot a
    · exact within_rigid G _ simple a

namespace SignatureImage

def guardRow (fs : Body) (q : Eqn × Nat) : Eqn :=
  ⟨fs.zipIdx.map (fun p => coordinate p.2 q.2),q.1.rhs⟩

theorem guard_idx {G : Equations} {fs : Body} {q : Eqn × Nat} (hq : q ∈ G.zipIdx) :
    (guardRow fs q,q.2) ∈ (guard G fs).zipIdx := by
  apply List.mk_mem_zipIdx_iff_getElem?.mpr
  simp only [guard,List.getElem?_map,List.getElem?_zipIdx,List.mem_zipIdx_iff_getElem?.mp hq,
    Nat.zero_add,Option.map_some,guardRow]

private theorem projected_value (G : Equations) (fs : Body) (p : Factor × Nat) (hp : p ∈ fs.zipIdx)
    (q : Eqn × Nat) (hq : q ∈ G.zipIdx) (w : Assignment) :
    value (names G p.2) (guardRow fs q) w = w (coordinate p.2 q.2) := by
  let v := coordinate p.2 q.2
  let vs := fs.zipIdx.map (fun x => coordinate x.2 q.2)
  have inScope : v ∈ names G p.2 := names_exact.mpr ⟨q.2,List.snd_lt_of_mem_zipIdx hq,rfl⟩
  have inRow : v ∈ vs := List.mem_map_of_mem hp
  have nd : vs.Nodup := by
    have nd := List.nodup_range' (s := 0) (n := fs.length)
    rw [← List.zipIdx_map_snd 0 fs] at nd
    unfold vs
    rw [show (fun x : Factor × Nat => coordinate x.2 q.2) = (fun i => coordinate i q.2) ∘ Prod.snd from rfl,
      ← List.map_map]
    exact nd.map (fun i j h => (coordinate_inj h).1)
  let kept := vs.filter ((names G p.2).contains ·)
  have present : v ∈ kept := List.mem_filter.mpr ⟨inRow,List.contains_iff_mem.mpr inScope⟩
  have only (k : Nat) (hk : k ∈ kept) : k ∈ [v] := by
    obtain ⟨inRow,inScope⟩ := List.mem_filter.mp hk
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp inRow
    obtain ⟨j,_,hit⟩ := names_exact.mp (List.contains_iff_mem.mp inScope)
    have same := (coordinate_inj hit).1
    exact List.mem_singleton.mpr (congrArg (fun i => coordinate i q.2) same.symm)
  have one : kept = [v] := by
    have length : kept.length ≤ 1 := (nd.filter _).length_le_of_subset only
    have nonempty := List.length_pos_of_mem present
    obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp (by omega : kept.length=1)
    rw [hk] at present ⊢
    exact congrArg List.singleton (List.mem_singleton.mp present).symm
  change (kept.map w).sum = w v
  rw [one]
  simp

theorem image_moves (G : Equations) (fs : Body) (p : Factor × Nat) (hp : p ∈ fs.zipIdx)
    {s : Nat → Bool} (moves : Moves (guard G fs) (factor G p.2 p.1) s) : Moves G p.1 s := by
  intro a sat
  let w := coordinatesOf G fs a
  have link := coordinates_describe G fs a p hp
  obtain ⟨v,ok,changeSig⟩ := moves w ((factor_exact ..).mpr ⟨a,sat,link⟩)
  obtain ⟨b,newSat,newLink⟩ := (factor_exact ..).mp ok
  refine ⟨b,newSat,fun q hq => ?_⟩
  have row := changeSig (guardRow fs q,q.2) (guard_idx hq)
  change value (names G p.2) _ v = value (names G p.2) _ w + s q.2 at row
  have prior : w (coordinate p.2 q.2) = value p.1.1 q.1 a := link q hq
  rw [projected_value G fs p hp q hq v,projected_value G fs p hp q hq w,newLink q hq,prior] at row
  exact row

theorem image_rigid (G : Equations) (fs : Body) (p : Factor × Nat) (hp : p ∈ fs.zipIdx)
    (fixed : Rigid G p.1) : Rigid (guard G fs) (factor G p.2 p.1) := by
  intro s moves q hq
  have bound : q.2 < G.length := by simpa only [guard_length,Nat.add_zero] using List.snd_lt_of_mem_zipIdx hq
  have orig : (G[q.2],q.2) ∈ G.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem bound)
  exact fixed s (image_moves G fs p hp moves) (G[q.2],q.2) orig

theorem compiled_rigid (G : Equations) (fs : Body) (fixed : ∀ f ∈ complete G fs, Rigid G f) :
    ∀ f ∈ (compile G fs).2, Rigid (compile G fs).1 f := by
  intro f hf
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
  exact image_rigid G _ p hp (fixed p.1 (List.fst_mem_of_mem_zipIdx hp))

end SignatureImage

def RowMinimal (G : Equations) : Prop := ∀ H : Equations,
  (∀ a, H.Holds a ↔ G.Holds a) → G.length ≤ H.length

theorem settle_of_rigid (G : Equations) (fs : Body) (valid : Valid fs)
    (fixed : ∀ f ∈ SignatureImage.complete G fs, Rigid G f) (minimal : RowMinimal G)
    (minimalImage : RowMinimal (SignatureImage.compile G fs).1) : settle (G,fs) = (G,fs) := by
  have earlier : G.length ≤ (checkRows G fs).length :=
    minimal _ (rigid_checkRows G fs valid (fun f hf => fixed f (List.mem_append_left _ hf)))
  let p := SignatureImage.compile G fs
  have later : G.length ≤ (imageBlock G fs).1.length := by
    have size : p.1.length = G.length := SignatureImage.guard_length ..
    exact size.symm.le.trans (minimalImage _ (rigid_checkRows p.1 p.2 (SignatureImage.compile_valid G fs)
      (SignatureImage.compiled_rigid G fs fixed)))
  have stop : G.length ≤ (selectBlock G fs).1.length := by
    unfold selectBlock
    dsimp only
    split
    · exact earlier
    · split
      · exact later
      · exact earlier
  rw [settle,dite_eq_right (Nat.not_lt_of_ge stop)]

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.rigid_checkRows
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.image_rigid
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.settle_of_rigid
