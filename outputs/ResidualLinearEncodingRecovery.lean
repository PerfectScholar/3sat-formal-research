import ResidualScopeGuardStarLinearNative
import CslibFrontier.Foundations.Data.List.Dedup

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.Recovery

open Cslib.Logic.PL

set_option maxHeartbeats 820000
set_option maxRecDepth 4400

def copyName (v : Nat) : Bool := (v % 2 == 1) && ((v / 2) % 14 == 1)

def isCore (r : Clause Nat) : Bool := r.all (copyName ∘ Prod.fst)

def firstName (r : Clause Nat) : Nat := (r.getD 0 (1,false)).1

def secondName (r : Clause Nat) : Nat := (r.getD 1 (0,false)).1

def marker (u : Nat) (r : Clause Nat) : Bool :=
  (firstName r % 2 == 0) && (secondName r == u + 2)

def lookup (f : CNF Nat) (u : Nat) : Nat := firstName ((f.find? (marker u)).getD []) / 2

def readRow (f : CNF Nat) (r : Clause Nat) : Clause Nat :=
  r.map (fun l => (lookup f l.1,l.2))

def readEncoding (f : CNF Nat) : CNF Nat := (f.filter isCore).map (readRow f)

private theorem address_copy (i j t : Nat) (bounded : t < 14) :
    copyName (address i j t) = (t == 1) := by
  have odd : address i j t % 2 = 1 := by unfold address; omega
  have slot : (address i j t / 2) % 14 = t := by unfold address; omega
  simp [copyName,odd,slot]

private theorem core_kept (p : Indexed) : isCore (core p) = true := by
  apply List.all_eq_true.mpr
  intro l used
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp used
  exact address_copy p.2 j 1 (by decide)

private theorem packet_skipped (p : Indexed) (j : Nat) {r : Clause Nat} (inside : r ∈ packet p j) :
    isCore r = false := by
  obtain ⟨s,used,rfl⟩ := List.mem_map.mp inside
  apply Bool.eq_false_of_not_eq_true
  intro picked
  have detects : HornPair.demo.all (fun q => q.any (fun l => l.1 != 1 && l.1 < 14)) = true := by
    decide +kernel
  obtain ⟨l,hl,n⟩ := List.any_eq_true.mp (List.all_eq_true.mp detects s used)
  have test := List.all_eq_true.mp picked (Prod.map (rename p j) id l) (List.mem_map_of_mem hl)
  obtain ⟨apart,small⟩ := Bool.and_eq_true_iff.mp n
  have apart' : l.1 ≠ 1 := by simpa using apart
  change copyName (rename p j l.1) = true at test
  by_cases zero : l.1 = 0
  · have even : original (read p j).1 % 2 = 0 := by unfold original; omega
    simp [rename,zero,copyName,even] at test
  · simp only [rename,zero,ite_false,address_copy p.2 j l.1 (of_decide_eq_true small)] at test
    exact apart' (beq_iff_eq.mp test)

private theorem filter_block (p : Indexed) : (block p).filter isCore = [core p] := by
  rw [block,List.filter_cons_of_pos (core_kept p)]
  have rest : ((List.range 3).flatMap (packet p)).filter isCore = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr => by
      obtain ⟨j,_,seen⟩ := List.mem_flatMap.mp hr
      rw [packet_skipped p j seen]
      decide)
  rw [rest]

private theorem filter_coded (f : CNF Nat) : (encode f).filter isCore = f.zipIdx.map core := by
  unfold encode
  induction f.zipIdx with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatMap_cons,List.filter_append,filter_block,ih,List.singleton_append,List.map_cons]

private theorem core_index {p q : Indexed} (same : core p = core q) : p.2 = q.2 := by
  have eq := congrArg firstName same
  change address p.2 0 1 = address q.2 0 1 at eq
  unfold address at eq
  omega

private theorem core_list_nodup (f : CNF Nat) : (f.zipIdx.map core).Nodup := by
  have nd : (f.zipIdx.map Prod.snd).Pairwise (· ≠ ·) := List.nodup_zipIdx_map_snd f
  change (f.zipIdx.map core).Pairwise (· ≠ ·)
  rw [List.pairwise_map] at nd ⊢
  exact nd.imp (fun neq eq => neq (core_index eq))

private theorem marker_kept (p : Indexed) (j : Nat) :
    ∃ r ∈ packet p j, marker (address p.2 j 1) r = true := by
  let tag : Clause Nat := [(0,true),(2,false),(3,true)]
  have row : tag ∈ HornPair.demo := by decide +kernel
  refine ⟨tag.relabel (rename p j),List.mem_map_of_mem row,?_⟩
  change ((original (read p j).1 % 2 == 0) &&
    (address p.2 j 2 == address p.2 j 1 + 2)) = true
  have even : original (read p j).1 % 2 = 0 := by unfold original; omega
  have shift : address p.2 j 2 = address p.2 j 1 + 2 := by unfold address; omega
  simp [even,shift]

private theorem marker_sound {f : CNF Nat} {p : Indexed} (located : p ∈ f.zipIdx)
    {j : Nat} (limit : j < 3) {r : Clause Nat} (present : r ∈ encode f)
    (hit : marker (address p.2 j 1) r = true) : firstName r = original (read p j).1 := by
  obtain ⟨q,hq,branch⟩ := List.mem_flatMap.mp present
  obtain ⟨even,next⟩ := Bool.and_eq_true_iff.mp hit
  rcases List.mem_cons.mp branch with rfl | packetRow
  · have parity : firstName (core q) % 2 = 1 := by
      change address q.2 0 1 % 2 = 1
      unfold address
      omega
    rw [parity] at even
    contradiction
  · obtain ⟨k,hk,localRow⟩ := List.mem_flatMap.mp packetRow
    have kLimit := List.mem_range.mp hk
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp localRow
    obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp (HornPair.demo_linear.1 s hs).1
    change ((rename q k a.1) % 2 == 0) = true at even
    change (rename q k b.1 == address p.2 j 1 + 2) = true at next
    change rename q k a.1 = original (read p j).1
    have zero : a.1 = 0 := by
      by_contra nz
      have parity : address q.2 k a.1 % 2 = 1 := by unfold address; omega
      simp [rename,nz,parity] at even
    have nonzero : b.1 ≠ 0 := by
      intro z
      have eq : original (read q k).1 = address p.2 j 1 + 2 := by
        simpa [rename,z] using beq_iff_eq.mp next
      unfold original address at eq
      omega
    have ranges : ∀ c ∈ HornPair.demo, ∀ l ∈ c,l.1 < 14 := by decide +kernel
    have bLimit := ranges [a,b,d] hs b (by simp)
    have addressMatch : address q.2 k b.1 = address p.2 j 1 + 2 := by
      simpa [rename,nonzero] using beq_iff_eq.mp next
    unfold address at addressMatch
    have sameIndex : q.2 = p.2 := by omega
    have sameSlot : k = j := by omega
    have same := same_index hq located sameIndex
    simp [rename,zero,same,sameSlot]

private theorem lookup_exact {f : CNF Nat} {p : Indexed} (located : p ∈ f.zipIdx)
    {j : Nat} (limit : j < 3) :
    lookup (encode f).dedup (address p.2 j 1) = (read p j).1 := by
  unfold lookup
  cases found : (encode f).dedup.find? (marker (address p.2 j 1)) with
  | none =>
    obtain ⟨r,hr,yes⟩ := marker_kept p j
    have used : r ∈ (encode f).dedup := List.mem_dedup.mpr (List.mem_flatMap.mpr
      ⟨p,located,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr limit,hr⟩)⟩)
    exact ((List.find?_eq_none.mp found) r used yes).elim
  | some r =>
    have used : r ∈ encode f := List.mem_dedup.mp (List.mem_of_find?_eq_some found)
    have eq := marker_sound located limit used (List.find?_some found)
    change firstName r / 2 = (read p j).1
    rw [eq,original]
    omega

private theorem read_core {f : CNF Nat} {p : Indexed} (located : p ∈ f.zipIdx)
    (length : p.1.length = 3) : readRow (encode f).dedup (core p) = p.1 := by
  have names : readRow (encode f).dedup (core p) = (List.range 3).map (read p) := by
    unfold readRow core
    rw [List.map_map]
    apply List.map_congr_left
    intro j hj
    change (lookup (encode f).dedup (address p.2 j 1),(read p j).2) = read p j
    rw [lookup_exact located (List.mem_range.mp hj)]
  rw [names]
  obtain ⟨c,i⟩ := p
  obtain ⟨a,b,d,rfl⟩ := List.length_eq_three.mp length
  rfl

theorem read_encode_dedup {f : CNF Nat} (length : ∀ r ∈ f, r.length = 3) :
    readEncoding (encode f).dedup = f := by
  rw [readEncoding,← List.dedup_filter,filter_coded,List.dedup_eq_self.mpr (core_list_nodup f),List.map_map]
  have rows : f.zipIdx.map (readRow (encode f).dedup ∘ core) = f.zipIdx.map Prod.fst :=
    List.map_congr_left (fun p hp => read_core hp (length _ (List.fst_mem_of_mem_zipIdx hp)))
  rw [rows]
  simp

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding.Recovery
