import ResidualLinearTwoPinSharp
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Sublists

namespace CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams

open Finset

def encode (xs : List Nat) : Nat := xs.foldr (fun x m => 2^x ||| m) 0

theorem encode_bit (xs : List Nat) (v : Nat) : (encode xs).testBit v = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [encode]
  | cons x xs ih =>
    change (2^x ||| encode xs).testBit v = true ↔ v ∈ x :: xs
    rw [Nat.testBit_or,Bool.or_eq_true_iff,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    exact or_congr eq_comm Iff.rfl

def names (w : Nat) : List Nat := (List.range 6).filter w.testBit

theorem mem_names {w v : Nat} : v ∈ names w ↔ v < 6 ∧ w.testBit v = true := by
  simp [names]

def width (w : Nat) : Nat := (names w).length

private def singleOrEmpty (w : Nat) : Bool := (w &&& (w-1)) == 0

private theorem single_correct (w : Fin 64) : singleOrEmpty w.val = true ↔ width w.val ≤ 1 := by
  revert w
  decide +kernel

theorem meet_check {r s : Nat} (bound : r < 64) : singleOrEmpty (r &&& s) = true ↔ width (r &&& s) ≤ 1 :=
  single_correct ⟨r &&& s,lt_of_le_of_lt Nat.and_le_left bound⟩

private def family (k : Nat) : List Nat := (List.range 64).filter (fun w => width w == k)

private def linear : List Nat → Bool
  | [] => true
  | r :: rs => (rs.all fun s => singleOrEmpty (r &&& s)) && linear rs

theorem linear_exact {xs : List Nat} (bounded : ∀ r ∈ xs, r < 64) :
    linear xs = true ↔ xs.Pairwise fun r s => width (r &&& s) ≤ 1 := by
  induction xs with
  | nil => simp [linear]
  | cons r rs ih =>
    rw [linear,Bool.and_eq_true_iff,List.all_eq_true,List.pairwise_cons,ih (fun s hs => bounded s (List.mem_cons_of_mem _ hs))]
    exact and_congr (forall_congr' fun s => forall_congr' fun _ => meet_check (bounded r List.mem_cons_self)) Iff.rfl

private def degreeReady (rs : List Nat) : Bool :=
  (List.range 6).all fun v => rs.countP (fun r => r.testBit v) ≤ 2

private def candidates (t : Nat) : List (List Nat) :=
  ((family 3).sublistsLen t).flatMap fun wide =>
    if linear wide then
      let edges := (family 2).filter (fun r => wide.all fun s => singleOrEmpty (r &&& s))
      (((edges.sublistsLen (7-t)).filter degreeReady).map fun short => short ++ wide)
    else []

def diagrams : List (List Nat) :=
  [[9,17,10,34,20,36,7],
   [33,10,18,12,20,7,25],[33,10,18,12,36,7,25],[10,18,12,36,48,7,25],
   [9,17,10,18,36,7,56],[9,17,10,34,20,7,56],
   [33,18,12,20,7,25,42],[33,18,20,36,7,25,42],
   [33,18,12,7,25,42,52]]

def rename (p : List Nat) (w : Nat) : Nat := encode ((names w).map fun v => p[v]?.getD 0)

private def orbitCodes : List Nat := diagrams.flatMap fun shape =>
  (List.range 6).permutations'.map fun p => encode (shape.map (rename p))

private def mergeCodes : Nat → List Nat → List Nat → List Nat
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x :: xs, y :: ys =>
    if x ≤ y then x :: mergeCodes k xs (y :: ys) else y :: mergeCodes k (x :: xs) ys

private theorem mem_mergeCodes (x k : Nat) (xs ys : List Nat) :
    x ∈ mergeCodes k xs ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction k generalizing xs ys with
  | zero => simp [mergeCodes]
  | succ k ih =>
    rcases xs with _ | ⟨u,us⟩
    · simp [mergeCodes]
    rcases ys with _ | ⟨v,vs⟩
    · simp [mergeCodes]
    dsimp only [mergeCodes]
    split <;> simp only [List.mem_cons,ih] <;> tauto

private def sortCodes : Nat → List Nat → List Nat
  | 0, l => l
  | _+1, [] => []
  | _+1, [a] => [a]
  | fuel+1, a :: b :: rest =>
    let l := a :: b :: rest
    let middle := l.length / 2
    mergeCodes l.length (sortCodes fuel (l.take middle)) (sortCodes fuel (l.drop middle))

private theorem mem_sortCodes (x fuel : Nat) (xs : List Nat) : x ∈ sortCodes fuel xs ↔ x ∈ xs := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ fuel ih =>
    rcases xs with _ | ⟨a,_ | ⟨b,rest⟩⟩
    · rfl
    · rfl
    simp only [sortCodes,mem_mergeCodes,ih,← List.mem_append,List.take_append_drop]

private def scanCodes : Nat → List Nat → List Nat → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | _+1, _ :: _, [] => false
  | fuel+1, x :: xs, y :: ys =>
    if x == y then scanCodes fuel xs (y :: ys)
    else if y < x then scanCodes fuel (x :: xs) ys else false

private theorem scan_sound {wanted catalog : List Nat} {fuel : Nat}
    (found : scanCodes fuel wanted catalog = true) : wanted ⊆ catalog := by
  induction fuel generalizing wanted catalog with
  | zero => cases wanted <;> simp_all [scanCodes]
  | succ fuel ih =>
    rcases wanted with _ | ⟨x,xs⟩
    · simp
    rcases catalog with _ | ⟨y,ys⟩
    · contradiction
    dsimp only [scanCodes] at found
    split at found
    · rename_i eq
      intro z used
      rcases List.mem_cons.mp used with rfl | tail
      · exact List.mem_cons.mpr (.inl (beq_iff_eq.mp eq))
      · exact ih found tail
    · split at found
      · exact fun z used => List.mem_cons_of_mem _ (ih found used)
      · contradiction

private def checked (t : Nat) : Bool :=
  let wanted := sortCodes 14 ((candidates t).map encode)
  let catalog := sortCodes 14 orbitCodes
  scanCodes (wanted.length + catalog.length) wanted catalog

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
private theorem table_one : checked 1 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
private theorem table_two : checked 2 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
private theorem table_three : checked 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 24000000 in
private theorem table_four : checked 4 = true := by decide +kernel

private theorem checked_range (t : Nat) (low : 1 ≤ t) (high : t ≤ 4) : checked t = true := by
  have branch : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
  rcases branch with rfl | rfl | rfl | rfl
  · exact table_one
  · exact table_two
  · exact table_three
  · exact table_four

set_option maxRecDepth 8000 in

theorem covered {s : Finset Nat} (size : s.card = 7)
    (proper : ∀ r ∈ s,r < 64 ∧ (width r = 2 ∨ width r = 3))
    (pairing : ∀ r ∈ s, ∀ t ∈ s,r ≠ t → width (r &&& t) ≤ 1)
    (few : ∀ v < 6, ((s.filter fun r => width r = 2).filter fun r => r.testBit v).card ≤ 2)
    (low : 1 ≤ (s.filter fun r => width r = 3).card) (high : (s.filter fun r => width r = 3).card ≤ 4) :
    ∃ diagram ∈ diagrams, ∃ p ∈ (List.range 6).permutations',
      ∀ r, r ∈ s ↔ r ∈ diagram.map (rename p) := by
  classical
  let ws := (family 3).filter (fun r => decide (r ∈ s))
  let es := (family 2).filter fun r => ws.all fun w => singleOrEmpty (r &&& w)
  let bs := es.filter (fun r => decide (r ∈ s))
  let t := (s.filter fun r => width r = 3).card
  have wset : ws.toFinset = s.filter fun r => width r = 3 := by
    ext r
    simp only [ws,family,List.mem_toFinset,List.mem_filter,List.mem_range,beq_iff_eq,decide_eq_true_eq,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(proper r h.1).1,h.2⟩,h.1⟩⟩
  have wnodup : ws.Nodup := (List.nodup_range.filter _).filter _
  have wlen : ws.length = t := by rw [← List.toFinset_card_of_nodup wnodup,wset]
  have bset : bs.toFinset = s.filter fun r => width r = 2 := by
    ext r
    simp only [bs,es,family,List.mem_toFinset,List.mem_filter,List.mem_range,beq_iff_eq,decide_eq_true_eq,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.2,h.1.1.2⟩
    · intro h
      refine ⟨⟨⟨(proper r h.1).1,h.2⟩,List.all_eq_true.mpr ?_⟩,h.1⟩
      intro w hw
      have picked : w ∈ s.filter (fun r => width r = 3) := wset ▸ List.mem_toFinset.mpr hw
      obtain ⟨used,weight⟩ := Finset.mem_filter.mp picked
      apply (meet_check (proper r h.1).1).mpr
      exact pairing r h.1 w used (fun eq => by rw [eq,weight] at h; omega)
  have bnodup : bs.Nodup := ((List.nodup_range.filter _).filter _).filter _
  have balance : (s.filter fun r => width r = 2).card + t = s.card := by
    have alt : (s.filter fun r => width r = 3) = s.filter (fun r => ¬ width r = 2) := by
      apply Finset.filter_congr
      intro r old
      rcases (proper r old).2 with h | h <;> simp [h]
    change (s.filter fun r => width r = 2).card + (s.filter fun r => width r = 3).card = s.card
    rw [alt,Finset.card_filter_add_card_filter_not]
  have blen : bs.length = 7-t := by rw [← List.toFinset_card_of_nodup bnodup,bset]; omega
  have wp (r : Nat) (used : r ∈ ws) : r ∈ s := (Finset.mem_filter.mp (wset ▸ List.mem_toFinset.mpr used)).1
  have linW : linear ws = true := (linear_exact (fun r hr => (proper r (wp r hr)).1)).mpr
    ((List.pairwise_iff_forall_sublist).mpr (fun {r w} sub => by
      have both := sub.subset
      have pair := sub.nodup wnodup
      exact pairing r (wp r (both (by simp))) w (wp w (both (by simp))) (by simpa using pair)))
  have deg : degreeReady bs = true := List.all_eq_true.mpr (fun v hv => by
    apply decide_eq_true
    rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (bnodup.filter _),List.toFinset_filter,bset]
    exact few v (List.mem_range.mp hv))
  have candidate : bs ++ ws ∈ candidates t := List.mem_flatMap.mpr
    ⟨ws,List.mem_sublistsLen.mpr ⟨List.filter_sublist,wlen⟩,by
      rw [ite_eq_left linW]
      exact List.mem_map.mpr ⟨bs,List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨List.filter_sublist,blen⟩,deg⟩,rfl⟩⟩
  have ready := checked_range t low high
  have key : encode (bs ++ ws) ∈ (candidates t).map encode := List.mem_map_of_mem candidate
  have sorted : encode (bs ++ ws) ∈ sortCodes 14 ((candidates t).map encode) :=
    (mem_sortCodes ..).mpr key
  have inSorted : encode (bs ++ ws) ∈ sortCodes 14 orbitCodes :=
    scan_sound ready sorted
  have inTable : encode (bs ++ ws) ∈ orbitCodes := (mem_sortCodes ..).mp inSorted
  obtain ⟨d,shape,matchCode⟩ := List.mem_flatMap.mp inTable
  obtain ⟨p,hp,codeEq⟩ := List.mem_map.mp matchCode
  refine ⟨d,shape,p,hp,fun r => ?_⟩
  rw [← encode_bit,codeEq,encode_bit,List.mem_append]
  have bmem : r ∈ bs ↔ r ∈ s ∧ width r = 2 := by rw [← List.mem_toFinset,bset,Finset.mem_filter]
  have wmem : r ∈ ws ↔ r ∈ s ∧ width r = 3 := by rw [← List.mem_toFinset,wset,Finset.mem_filter]
  rw [bmem,wmem]
  exact ⟨fun used => ((proper r used).2).elim (fun h => .inl ⟨used,h⟩) (fun h => .inr ⟨used,h⟩),
    fun found => found.elim And.left And.left⟩

end CanonicalResidual.LinearTwoPinMinimum.SevenDiagrams
