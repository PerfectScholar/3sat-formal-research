import ResidualAffineDenialOrbitTwoKernels

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineCoverLeaf (Query Denials)
open AffineRelativeBasis (select holds_append)
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

def sameKernel (base a b : Equations) : Prop :=
  Parallels.parallel (base ++ a) (base ++ b) = true

def AtMostTwo (q : Query) : Prop :=
  ∃ a b : Equations, ∀ d ∈ liveDenials q, sameKernel q.1 a d ∨ sameKernel q.1 b d

theorem sameKernel_symm {base a b : Equations} (h : sameKernel base a b) : sameKernel base b a :=
  (Parallels.parallel_exact ..).mpr fun x => ((Parallels.parallel_exact ..).mp h x).symm

theorem sameKernel_trans {base a b c : Equations}
    (x : sameKernel base a b) (y : sameKernel base b c) : sameKernel base a c :=
  (Parallels.parallel_exact ..).mpr fun a =>
    ((Parallels.parallel_exact ..).mp x a).trans ((Parallels.parallel_exact ..).mp y a)

theorem chart_sameKernel (base : Equations) (ds : Denials) :
    sameKernel base (chart base ds) (ds.headD []) := by
  apply (Parallels.parallel_exact ..).mpr
  intro h
  change (zeroRows (base ++ chart base ds)).Holds h ↔ (zeroRows (base ++ ds.headD [])).Holds h
  rw [zero_append,zero_append,holds_append,holds_append]
  have key0 : zeroRows (chart base ds) = chart base ds := by
    apply zero_on
    intro e he
    have fromInput := List.mem_reverse.mp ((AffineRelativeBasis.select_sublist ..).subset he)
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp fromInput
    rfl
  rw [key0]
  exact and_congr_right fun fit => AffineRelativeBasis.select_exact (zeroRows base)
    (zeroRows (ds.headD [])) h fit

theorem compile_uniform (q : Query)
    (unif : ∀ a ∈ liveDenials q, ∀ b ∈ liveDenials q,sameKernel q.1 a b) :
    ∃ t, Cells.compile q = some t := by
  have test : detects q.1 (chart q.1 (liveDenials q)) (liveDenials q) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    have first : (liveDenials q).headD [] ∈ liveDenials q := by
      cases seen : liveDenials q with
      | nil => rw [seen] at hd; contradiction
      | cons x xs => exact List.mem_cons_self
    exact sameKernel_trans (chart_sameKernel q.1 (liveDenials q)) (unif _ first d hd)
  let key := chart q.1 (liveDenials q)
  exact ⟨(key,occupied q.1 key (liveDenials q)),by simp [Cells.compile,assemble,test,key]⟩

private theorem left_live_source {q : Query} {d : Equations} (used : d ∈ (split q).1.2) :
    d ∈ liveDenials q ∧ sameKernel q.1 ((liveDenials q).headD []) d := List.mem_filter.mp used

private theorem right_live_source {q : Query} {d : Equations} (used : d ∈ (split q).2.2) :
    d ∈ liveDenials q ∧ ¬ sameKernel q.1 ((liveDenials q).headD []) d := by
  obtain ⟨inside,off⟩ := List.mem_filter.mp used
  exact ⟨inside,fun yes => Bool.false_ne_true ((congrArg Bool.not yes).symm.trans off)⟩

theorem compileBanks_available {q : Query} (few : AtMostTwo q) :
    ∃ t, compileBanks q = some t := by
  obtain ⟨a,b,classification⟩ := few
  have single : ∃ t, Cells.compile (split q).1 = some t := by
    apply compile_uniform
    intro x hx y hy
    have l := (left_live_source (live_mem.mp hx).1).2
    have r := (left_live_source (live_mem.mp hy).1).2
    exact sameKernel_trans (sameKernel_symm l) r
  have other : ∃ t, Cells.compile (split q).2 = some t := by
    apply compile_uniform
    intro x hx y hy
    obtain ⟨sourceX,noX⟩ := right_live_source (live_mem.mp hx).1
    obtain ⟨sourceY,noY⟩ := right_live_source (live_mem.mp hy).1
    have ref : (liveDenials q).headD [] ∈ liveDenials q := by
      cases present : liveDenials q with
      | nil => rw [present] at sourceX; contradiction
      | cons d ds => exact List.mem_cons_self
    rcases classification _ ref with atA | atB
    · have onlyB (d : Equations) (hd : d ∈ liveDenials q)
          (off : ¬ sameKernel q.1 ((liveDenials q).headD []) d) : sameKernel q.1 b d :=
        (classification d hd).resolve_left (fun hits => off (sameKernel_trans (sameKernel_symm atA) hits))
      exact sameKernel_trans (sameKernel_symm (onlyB x sourceX noX)) (onlyB y sourceY noY)
    · have onlyA (d : Equations) (hd : d ∈ liveDenials q)
          (off : ¬ sameKernel q.1 ((liveDenials q).headD []) d) : sameKernel q.1 a d :=
        (classification d hd).resolve_right (fun hits => off (sameKernel_trans (sameKernel_symm atB) hits))
      exact sameKernel_trans (sameKernel_symm (onlyA x sourceX noX)) (onlyA y sourceY noY)
  obtain ⟨l,hl⟩ := single
  obtain ⟨r,hr⟩ := other
  exact ⟨(l,r),by simp only [compileBanks,hl,hr,Option.bind_some,Option.map_some]⟩

theorem run_available {q : Query} (few : AtMostTwo q) : ∃ b, run q = some b := by
  obtain ⟨tables,done⟩ := compileBanks_available few
  unfold run
  split
  · exact ⟨_,by rw [done]; rfl⟩
  · exact ⟨false,rfl⟩

#print axioms chart_sameKernel
#print axioms compileBanks_available
#print axioms run_available

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.TwoKernels
