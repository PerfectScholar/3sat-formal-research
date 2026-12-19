import ResidualAffineCoverProjectedTriangleSplitCover

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SplitCover.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth
open DistinctSupports (support support_mem support_triple)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (Shape)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding (support_relabel)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
open SharedPhases (Phase)

set_option maxRecDepth 16000
set_option maxHeartbeats 3300000

def name (i v : Nat) : Nat := 1 + 256*i + v

def owner (v : Nat) : Nat := (v-1)/256

private def originalName (v : Nat) : Nat := (v-1)%256

def keys (i : Nat) : Names := SharedPhases.gates.map (name i)

def bridge (i : Nat) : Clause Nat := [(0,true),(name i 0,true),(name i 255,true)]

def copy (ps : List Phase) (i : Nat) : CNF Nat := (SharedPhases.family ps).relabel (name i)

def packet (ps : List Phase) (i : Nat) : CNF Nat := bridge i :: copy ps i

def network (ps : List Phase) (n : Nat) : CNF Nat := (List.range n).flatMap (packet ps)

private theorem name_inj (i : Nat) : Function.Injective (name i) := by
  intro u v same
  unfold name at same
  omega

private theorem name_ne_zero (i v : Nat) : name i v ≠ 0 := by unfold name; omega

private theorem owner_name (i : Nat) {v : Nat} (fits : v < 256) : owner (name i v) = i := by
  unfold owner name
  omega

private theorem original_name (i : Nat) {v : Nat} (fits : v < 256) : originalName (name i v) = v := by
  unfold originalName name
  omega

private theorem source_origin {ps : List Phase} {r : Clause Nat} (used : r ∈ SharedPhases.family ps) :
    ∃ p ∈ ps, ∃ e ∈ SharedPhases.edges, r = SharedPhases.row p e := by
  obtain ⟨p,hp,here⟩ := List.mem_flatMap.mp used
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp here
  exact ⟨p,hp,e,he,rfl⟩

private theorem source_range {ps : List Phase} {r : Clause Nat} (used : r ∈ SharedPhases.family ps)
    {v : Nat} (inRow : v ∈ support r) : v < 212 := by
  obtain ⟨p,_,e,_,rfl⟩ := source_origin used
  simp only [SharedPhases.row,support_triple,Finset.mem_insert,Finset.mem_singleton] at inRow
  have localRange (w : SharedPhases.Local) : SharedPhases.localName p w < 212 := by
    have hp := p.isLt
    have hw := w.isLt
    unfold SharedPhases.localName
    omega
  rcases inRow with rfl | rfl | rfl
  · exact e.1.isLt.trans (by decide)
  · exact localRange _
  · exact localRange _

private theorem indexed_name {ps : List Phase} {i : Nat} {r : Clause Nat} (used : r ∈ copy ps i)
    {v : Nat} (hit : v ∈ support r) : ∃ u < 212, v = name i u := by
  obtain ⟨old,found,rfl⟩ := List.mem_map.mp used
  rw [support_relabel] at hit
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hit
  exact ⟨u,source_range found hu,rfl⟩

private theorem bridge_shape (i : Nat) : Shape [bridge i] := by
  have apart : name i 0 ≠ name i 255 :=
    fun eq => (by decide : (0 : Nat) ≠ 255) (name_inj i eq)
  have zero : (0 : Nat) ∉ ({name i 0,name i 255} : Finset Nat) :=
    by simp [Ne.symm (name_ne_zero i 0),Ne.symm (name_ne_zero i 255)]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    refine ⟨rfl,?_⟩
    rw [bridge,support_triple,Finset.card_insert_of_notMem zero,Finset.card_pair apart]
  · intro r hr s hs diff
    exact (diff ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hs).symm)).elim
  · intro r hr s hs _ _ diff
    exact (diff ((List.mem_singleton.mp hr).trans (List.mem_singleton.mp hs).symm)).elim

private theorem packet_shape (ps : List Phase) (i : Nat) : Shape (packet ps i) := by
  apply (bridge_shape i).append ((SharedPhases.family_shape ps).relabel (name_inj i)) (name i 0)
  intro r hr s hs v both
  have eq : r = bridge i := List.mem_singleton.mp hr
  subst r
  obtain ⟨u,hu,placed⟩ := indexed_name hs (Finset.mem_inter.mp both).2
  have vIn := (Finset.mem_inter.mp both).1
  simp only [bridge,support_triple,Finset.mem_insert,Finset.mem_singleton] at vIn
  unfold name at placed ⊢
  rcases vIn with h | h | h
  · omega
  · exact h
  · unfold name at h
    omega

private theorem packet_owner {ps : List Phase} {i : Nat} {r : Clause Nat} (used : r ∈ packet ps i)
    {v : Nat} (hit : v ∈ support r) : v = 0 ∨ owner v = i := by
  rcases List.mem_cons.mp used with rfl | inCopy
  · simp only [bridge,support_triple,Finset.mem_insert,Finset.mem_singleton] at hit
    rcases hit with rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (owner_name _ (by decide))
    · exact .inr (owner_name _ (by decide))
  · obtain ⟨u,hu,rfl⟩ := indexed_name inCopy hit
    exact .inr (owner_name _ (by omega))

theorem network_shape (ps : List Phase) (n : Nat) : Shape (network ps n) := by
  have aux (is : List Nat) (disjoint : is.Nodup) : Shape (is.flatMap (packet ps)) := by
    induction is with
    | nil => exact ⟨⟨by simp,by simp⟩,by simp [NoTriangle]⟩
    | cons i rest ih =>
      have h := List.nodup_cons.mp disjoint
      refine (packet_shape ps i).append (ih h.2) 0 ?_
      intro r hr s hs v shared
      obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hs
      rcases packet_owner hr (Finset.mem_inter.mp shared).1 with zero | here
      · exact zero
      rcases packet_owner hq (Finset.mem_inter.mp shared).2 with zero | there
      · exact zero
      · exact (h.1 ((here.symm.trans there).symm ▸ hj)).elim
  exact aux _ (List.nodup_range)

private theorem restricted_row {ps : List Phase} {n : Nat} {b : Bool} {r : Clause Nat}
    (used : r ∈ (network ps n).restrict 0 b) :
    ∃ i, i < n ∧ (r ∈ copy ps i ∨ r = [(name i 0,true),(name i 255,true)]) := by
  obtain ⟨old,found,removed,rfl⟩ := CNF.mem_restrict.mp used
  obtain ⟨i,hi,part⟩ := List.mem_flatMap.mp found
  refine ⟨i,List.mem_range.mp hi,?_⟩
  rcases List.mem_cons.mp part with rfl | inCopy
  · cases b
    · exact .inr (by simp [bridge,name_ne_zero])
    · exact (removed List.mem_cons_self).elim
  · have unchanged : (old.filter (· != (0,!b))) = old := by
      apply List.filter_eq_self.mpr
      intro l hl
      apply bne_iff_ne.mpr
      intro eq
      rw [eq] at hl
      obtain ⟨u,_,same⟩ := indexed_name inCopy (support_mem.mpr ⟨_,hl,rfl⟩)
      exact name_ne_zero i u same.symm
    exact .inl (unchanged.symm ▸ inCopy)

theorem network_cofactor_cover (ps : List Phase) (n : Nat) (b : Bool) :
    CoveredParts ((network ps n).restrict 0 b) := by
  have whereCopy {i : Nat} {r : Clause Nat} (used : r ∈ copy ps i) {l : Literal Nat} (hl : l ∈ r) :
      owner l.1 = i := by
    obtain ⟨u,hu,whereName⟩ := indexed_name used (support_mem.mpr ⟨l,hl,rfl⟩)
    rw [whereName,owner_name _ (by omega)]
  apply covered_of_owners owner keys (by intro i; simp [keys,SharedPhases.gates])
  · intro r hr u hu v hv
    obtain ⟨i,_,here | rfl⟩ := restricted_row hr
    · exact (whereCopy here hu).trans (whereCopy here hv).symm
    · have each {l : Literal Nat} (hl : l ∈ [(name i 0,true),(name i 255,true)]) : owner l.1 = i := by
        rcases List.mem_cons.mp hl with rfl | hl
        · exact owner_name _ (by decide)
        · obtain rfl := List.mem_singleton.mp hl
          exact owner_name _ (by decide)
      exact (each hu).trans (each hv).symm
  · intro r hr wide l hl
    obtain ⟨i,_,here | rfl⟩ := restricted_row hr
    · have loc := whereCopy here hl
      obtain ⟨old,found,rfl⟩ := List.mem_map.mp here
      obtain ⟨phase,_,e,_,rfl⟩ := source_origin found
      have small : e.1.val ∈ SharedPhases.gates := by
        have fits := e.1.isLt
        simp [SharedPhases.gates]
        omega
      exact ⟨(name i e.1.val,!SharedPhases.bit phase e.1),List.mem_cons_self,
        loc ▸ List.mem_map_of_mem small⟩
    · simp at wide

private theorem width (ps : List Phase) (n : Nat) : ∀ r ∈ network ps n,r.length ≤ 3 :=
  fun r hr => ((network_shape ps n).1.1 r hr).1.le

theorem network_total {ps : List Phase} {n : Nat} (pos : 0 < n) : ∃ b,run (network ps n) = some b := by
  have link : bridge 0 ∈ network ps n :=
    List.mem_flatMap.mpr ⟨0,List.mem_range.mpr pos,List.mem_cons_self⟩
  have hub : 0 ∈ (network ps n).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,link,true,List.mem_cons_self⟩)
  exact run_of_split hub (width ps n) (network_cofactor_cover ps n false) (network_cofactor_cover ps n true)

theorem network_sat {ps : List Phase} {n : Nat} (pos : 0 < n) :
    (network ps n).Satisfiable ↔ (SharedPhases.family ps).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    have one : (copy ps 0).eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (CNF.eval_eq_true_iff ..).mp model r
        (List.mem_flatMap.mpr ⟨0,List.mem_range.mpr pos,List.mem_cons_of_mem _ hr⟩)
    exact ⟨a ∘ name 0,by simpa only [copy,CNF.eval_relabel] using one⟩
  · rintro ⟨a,model⟩
    let glued (v : Nat) := if v = 0 then true else a (originalName v)
    refine ⟨glued,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨i,_,here⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp here with rfl | inCopy
    · exact (Clause.eval_eq_true_iff ..).mpr ⟨(0,true),List.mem_cons_self,rfl⟩
    · have solves : (copy ps i).eval glued = true := by
        rw [copy,CNF.eval_relabel]
        refine (CNF.eval_congr (τ := a) (fun v active => ?_)).trans model
        obtain ⟨row,used,bit,hl⟩ := CNF.mem_vars.mp active
        have range := source_range used (support_mem.mpr ⟨(v,bit),hl,rfl⟩)
        simp [glued,name_ne_zero,original_name _ (by omega : v < 256)]
      exact (CNF.eval_eq_true_iff ..).mp solves r inCopy


private def inRegion (xs : Names) (i : Nat) : Names := xs.filter (fun v => owner v == i)

private theorem pull_cover {ps : List Phase} {n i : Nat} (hi : i < n) {xs : Names}
    (covers : SourceBackdoor.Cover (SourceBackdoor.supports (network ps n)) xs) :
    SourceBackdoor.Cover (SourceBackdoor.supports (SharedPhases.family ps)) ((inRegion xs i).map originalName) := by
  intro scope used
  obtain ⟨r,hr,width,rfl⟩ := SourceBackdoor.supports_mem.mp used
  have listed : r.relabel (name i) ∈ network ps n :=
    List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_cons_of_mem _ (List.mem_map_of_mem hr)⟩
  have three : (r.relabel (name i)).length = 3 := by simpa [Clause.relabel] using width
  obtain ⟨v,appears,has⟩ := covers _ (SourceBackdoor.supports_mem.mpr ⟨_,listed,three,rfl⟩)
  obtain ⟨l',hl',rfl⟩ := List.mem_map.mp appears
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hl'
  change name i l.1 ∈ xs at has
  have range : l.1 < 256 := (source_range hr (support_mem.mpr ⟨l,hl,rfl⟩)).trans (by decide)
  refine ⟨l.1,List.mem_map_of_mem hl,List.mem_map.mpr ⟨name i l.1,?_,original_name _ range⟩⟩
  exact List.mem_filter.mpr ⟨has,beq_iff_eq.mpr (owner_name _ range)⟩

private theorem owned_sum (xs : Names) :
    (inRegion xs 0).length + (inRegion xs 1).length + (inRegion xs 2).length ≤ xs.length := by
  induction xs with
  | nil => decide
  | cons v xs ih =>
    by_cases first : owner v = 0
    · simp [inRegion,first] at ih ⊢
      omega
    · by_cases second : owner v = 1
      · simp [inRegion,second] at ih ⊢
        omega
      · by_cases third : owner v = 2
        · simp [inRegion,third] at ih ⊢
          omega
        · simp [inRegion,first,second,third] at ih ⊢
          omega

theorem global_cover_lower {ps : List Phase} {p : Phase} (pIn : p ∈ ps) {xs : Names}
    (covers : SourceBackdoor.Cover (SourceBackdoor.supports (network ps 3)) xs) : 12 ≤ xs.length := by
  have localBound (i : Nat) (hi : i < 3) : 4 ≤ (inRegion xs i).length := by
    simpa only [List.length_map] using SharedPhases.family_min_cover pIn (pull_cover hi covers)
  have a := localBound 0 (by decide)
  have b := localBound 1 (by decide)
  have c := localBound 2 (by decide)
  have h := owned_sum xs
  omega

theorem network_cover (ps : List Phase) (n : Nat) :
    ∃ xs : Names, xs.length = 4*n ∧ SourceBackdoor.Cover (SourceBackdoor.supports (network ps n)) xs := by
  let xs := (List.range n).flatMap keys
  have length (i : Nat) : (keys i).length = 4 := by simp [keys,SharedPhases.gates]
  have takeKey {i v : Nat} (hi : i ∈ List.range n) (hv : v ∈ keys i) : v ∈ xs :=
    List.mem_flatMap.mpr ⟨i,hi,hv⟩
  refine ⟨xs,by simp [xs,List.length_flatMap,length,List.map_const',List.sum_replicate,Nat.mul_comm],?_⟩
  intro row used
  obtain ⟨r,hr,_,rfl⟩ := SourceBackdoor.supports_mem.mp used
  obtain ⟨i,hi,inPacket⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp inPacket with rfl | inCopy
  · have first : (name i 0,true) ∈ bridge i := List.mem_cons_of_mem _ List.mem_cons_self
    exact ⟨name i 0,List.mem_map_of_mem first,takeKey hi (List.mem_map_of_mem List.mem_cons_self)⟩
  · obtain ⟨old,found,rfl⟩ := List.mem_map.mp inCopy
    obtain ⟨p,_,e,_,rfl⟩ := source_origin found
    have first : (name i e.1.val,!SharedPhases.bit p e.1) ∈
        (SharedPhases.row p e).relabel (name i) := List.mem_cons_self
    have named : e.1.val ∈ SharedPhases.gates := by
      have fits := e.1.isLt
      simp [SharedPhases.gates]
      omega
    exact ⟨name i e.1.val,List.mem_map_of_mem first,takeKey hi (List.mem_map_of_mem named)⟩

theorem network_size (ps : List Phase) (n : Nat) :
    (network ps n).length = n * (1 + 14 * ps.length) := by
  have packet_size (i : Nat) : (packet ps i).length = 1 + 14 * ps.length := by
    simp [packet,copy,CNF.relabel,SharedPhases.family_length,Nat.add_comm]
  simp [network,List.length_flatMap,packet_size,List.map_const',List.sum_replicate]

def full : CNF Nat := network SharedPhases.allPhases 3

theorem full_size : full.length = 675 := by rw [full,network_size]; rfl

theorem full_unsat : ¬ full.Satisfiable := fun sat =>
  SharedPhases.allPhases_unsat ((network_sat (by decide : 0 < 3)).mp sat)

theorem global_abstains : SharedPhases.run full = none := by
  have noCover : SourceBackdoor.choose full = none := by
    apply (SourceBackdoor.search_none_iff ..).mpr
    rintro ⟨xs,covers,small⟩
    have low := global_cover_lower (by simp [SharedPhases.allPhases] : (0 : Phase) ∈ SharedPhases.allPhases) covers
    have budget : SourceBackdoor.budget full = 9 := by
      rw [SourceBackdoor.budget,full_size]
      decide +kernel
    rw [budget] at small
    omega
  have source : SourceBackdoor.attempt full = none := by
    cases check : SourceBackdoor.narrow full <;> simp [SourceBackdoor.attempt,noCover,check]
  have shaped := network_shape SharedPhases.allPhases 3
  have old : ProjectedSource.runCNF full = none :=
    triangle_free_unsat_abstains shaped.1 shaped.2 full_unsat
  simp [SharedPhases.run,source,old]


private theorem hub_mem {ps : List Phase} {n : Nat} (pos : 0 < n) : 0 ∈ (network ps n).distinctVars := by
  have link : bridge 0 ∈ network ps n :=
    List.mem_flatMap.mpr ⟨0,List.mem_range.mpr pos,List.mem_cons_self⟩
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨_,link,true,List.mem_cons_self⟩)

set_option maxRecDepth 1200 in
set_option maxHeartbeats 400000 in
theorem network_hub_zone {ps : List Phase} {n : Nat} {v : Nat} (active : v ∈ (network ps n).distinctVars) :
    v ∈ Component.zone (network ps n) (Component.links (network ps n)) 0 := by
  let f := network ps n
  let known (u : Nat) := u ∈ Component.zone f (Component.links f) 0
  change known v
  obtain ⟨r,hr,pol,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp active)
  obtain ⟨i,hi,inPacket⟩ := List.mem_flatMap.mp hr
  have inside : i < n := List.mem_range.mp hi
  have centre : known 0 := Component.zone_seed (hub_mem (Nat.zero_le i |>.trans_lt inside))
  have reach {s : Clause Nat} (used : s ∈ packet ps i) {a b : Literal Nat}
      (ha : a ∈ s) (hb : b ∈ s) (found : known a.1) : known b.1 :=
    Component.zone_holds_row (List.mem_flatMap.mpr ⟨i,hi,used⟩ : s ∈ f) ha hb found
  have g0 : known (name i 0) :=
    reach (s := bridge i) List.mem_cons_self (a := (0,true)) (b := (name i 0,true))
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) centre
  rcases List.mem_cons.mp inPacket with rfl | inCopy
  · exact reach List.mem_cons_self (a := (0,true)) List.mem_cons_self hl centre
  · obtain ⟨old,h,rfl⟩ := List.mem_map.mp inCopy
    obtain ⟨p,hp,e,he,rfl⟩ := source_origin h
    have adj (d : SharedPhases.Edge) (used : d ∈ SharedPhases.edges) :
        (known (name i d.1.val) ↔ known (name i (SharedPhases.localName p d.2.1.1))) ∧
        (known (name i d.1.val) ↔ known (name i (SharedPhases.localName p d.2.2.1))) := by
      let s := (SharedPhases.row p d).relabel (name i)
      have found : s ∈ packet ps i :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_flatMap.mpr
          ⟨p,hp,List.mem_map_of_mem used⟩))
      have gate : (name i d.1.val,!SharedPhases.bit p d.1) ∈ s := List.mem_cons_self
      have first : (name i (SharedPhases.localName p d.2.1.1),d.2.1.2) ∈ s :=
        List.mem_cons_of_mem _ List.mem_cons_self
      have second : (name i (SharedPhases.localName p d.2.2.1),d.2.2.2) ∈ s :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      exact ⟨⟨reach found gate first,reach found first gate⟩,⟨reach found gate second,reach found second gate⟩⟩
    have a0 := adj ((0,(0,true),(1,true)) : SharedPhases.Edge) (by decide)
    have a1 := adj ((3,(1,false),(2,true)) : SharedPhases.Edge) (by decide)
    have a2 := adj ((1,(2,false),(3,true)) : SharedPhases.Edge) (by decide)
    have a3 := adj ((0,(3,false),(4,true)) : SharedPhases.Edge) (by decide)
    have a4 := adj ((3,(4,false),(5,true)) : SharedPhases.Edge) (by decide)
    have a6 := adj ((0,(6,false),(7,true)) : SharedPhases.Edge) (by decide)
    have a7 := adj ((2,(7,false),(8,true)) : SharedPhases.Edge) (by decide)
    have a8 := adj ((1,(8,false),(9,true)) : SharedPhases.Edge) (by decide)
    have a9 := adj ((0,(9,false),(10,true)) : SharedPhases.Edge) (by decide)
    have a10 := adj ((2,(10,false),(11,true)) : SharedPhases.Edge) (by decide)
    have a12 := adj ((2,(0,false),(12,true)) : SharedPhases.Edge) (by decide)
    have u0 := a0.1.mp g0
    have u1 := a0.2.mp g0
    have g3 := a1.1.mpr u1
    have u2 := a1.2.mp g3
    have g1 := a2.1.mpr u2
    have u3 := a2.2.mp g1
    have u4 := a3.2.mp g0
    have u5 := a4.2.mp g3
    have u6 := a6.1.mp g0
    have u7 := a6.2.mp g0
    have g2 := a7.1.mpr u7
    have u8 := a7.2.mp g2
    have u9 := a8.2.mp g1
    have u10 := a9.2.mp g0
    have u11 := a10.2.mp g2
    have u12 := a12.2.mp g2
    have gatesReached (c : SharedPhases.Color) : known (name i c.val) := by
      fin_cases c
      · exact g0
      · exact g1
      · exact g2
      · exact g3
    have localsReached (u : SharedPhases.Local) : known (name i (SharedPhases.localName p u)) := by
      fin_cases u
      · exact u0
      · exact u1
      · exact u2
      · exact u3
      · exact u4
      · exact u5
      · exact u6
      · exact u7
      · exact u8
      · exact u9
      · exact u10
      · exact u11
      · exact u12
    change (v,pol) ∈ [(name i e.1.val,!SharedPhases.bit p e.1),
      (name i (SharedPhases.localName p e.2.1.1),e.2.1.2),
      (name i (SharedPhases.localName p e.2.2.1),e.2.2.2)] at hl
    rcases List.mem_cons.mp hl with same | rest
    · rw [show v = name i e.1.val from congrArg Prod.fst same]
      exact gatesReached e.1
    rcases List.mem_cons.mp rest with same | rest
    · rw [show v = name i (SharedPhases.localName p e.2.1.1) from congrArg Prod.fst same]
      exact localsReached e.2.1.1
    · have same := List.mem_singleton.mp rest
      rw [show v = name i (SharedPhases.localName p e.2.2.1) from congrArg Prod.fst same]
      exact localsReached e.2.2.1

theorem complete_piece {f : CNF Nat} {h : Nat} {p : HullSplit.Piece}
    (has : [] ∉ f) (points : ∀ v ∈ f.distinctVars,v ∈ Component.zone f (Component.links f) h)
    (used : p ∈ HullSplit.pieces f) : p.2 = f := by
  obtain ⟨_,hs,rfl⟩ := List.mem_map.mp used
  obtain ⟨u,active,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hs)
  have same := Component.zone_eq_on_overlap (Component.zone_seed active) (points u active)
  rw [same]
  apply List.filter_eq_self.mpr
  intro r hr
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (fun e => has (e ▸ hr))
  have hit : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)
  exact List.any_eq_true.mpr ⟨l,hl,List.contains_iff_mem.mpr (points l.1 hit)⟩

theorem no_local_reply {f : CNF Nat} (noEmpty : [] ∉ f)
    (unsat : ¬ f.Satisfiable) (quiet : ∀ p ∈ HullSplit.pieces f, leaf p.2 = none) : component f = none := by
  cases h : component f with
  | none => rfl
  | some b =>
    cases b
    · rw [component,ite_eq_right (by simpa using noEmpty)] at h
      unfold HullSplit.meet at h
      split at h
      · rename_i rejected
        obtain ⟨p,used,failed⟩ := List.mem_map.mp (List.contains_iff_mem.mp rejected)
        rw [quiet p used] at failed
        contradiction
      · split at h <;> contradiction
    · exact (unsat ((component_exact h).mp rfl)).elim

theorem unsplit_abstains : component full = none := by
  have noCover : choose full = none := by
    apply (SourceBackdoor.search_none_iff ..).mpr
    rintro ⟨xs,cover,small⟩
    have lower := global_cover_lower (by simp [SharedPhases.allPhases] : (0 : Phase) ∈ SharedPhases.allPhases) cover
    omega
  have quiet : leaf full = none := by cases h : SourceBackdoor.narrow full <;> simp [leaf,noCover,h]
  have noEmpty : [] ∉ full := by
    intro seen
    have three := (network_shape SharedPhases.allPhases 3).1.1 [] seen
    exact (by decide : ([] : Clause Nat).length ≠ 3) three.1
  apply no_local_reply noEmpty full_unsat
  intro p used
  have reaches (v : Nat) (active : v ∈ full.distinctVars) :=
    network_hub_zone (ps := SharedPhases.allPhases) (n := 3) active
  exact (congrArg leaf (complete_piece noEmpty reaches used)).trans quiet


theorem full_refuted : run full = some false := by
  obtain ⟨b,hit⟩ := network_total (ps := SharedPhases.allPhases) (by decide : 0 < 3)
  have answer : b = false := Bool.eq_false_iff.mpr (fun yes => full_unsat ((run_exact hit).mp yes))
  exact answer ▸ hit

theorem incomplete_accepted (p : Phase) (n : Nat) (pos : 0 < n) :
    run (network (SharedPhases.allPhases.filter (· != p)) n) = some true := by
  obtain ⟨b,hit⟩ := network_total (ps := SharedPhases.allPhases.filter (· != p)) pos
  have live := (SharedPhases.family_sat_iff (SharedPhases.allPhases.filter (· != p))).mpr ⟨p,by simp⟩
  have yes := (run_exact hit).mpr ((network_sat pos).mpr live)
  exact yes ▸ hit


end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.SplitCover.Controls
