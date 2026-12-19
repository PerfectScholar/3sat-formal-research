import ResidualColourPairBoundary

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank

open Erase (Pattern inspect kept outsideNeighbours erase)
open PairBoundary (Hue allows seen Universal Common)
open ColourDomain.HallPeel (neighbourhood mem_neighbourhood)

def shape (p : Pattern) : Bool :=
  p.2.2.all fun c =>
    !p.2.1.contains c && p.2.2.all (fun d => !adjacent p.1 c d) &&
      decide ((outsideNeighbours p c).length ≤ 2)

theorem checked_cell {p : Pattern} (good : shape p = true) {c : Nat} (used : c ∈ p.2.2) :
    c ∉ p.2.1 ∧ (∀ d ∈ p.2.2,adjacent p.1 c d = false) ∧ (outsideNeighbours p c).length ≤ 2 := by
  have h := List.all_eq_true.mp good c used
  have ⟨⟨apart,independent⟩,size⟩ := (Bool.and_eq_true_iff.mp h).imp Bool.and_eq_true_iff.mp id
  exact ⟨fun inH => Bool.false_ne_true ((by simpa using apart : p.2.1.contains c = false).symm.trans
      (List.contains_iff_mem.mpr inH)),
    fun d inBank => by simpa using List.all_eq_true.mp independent d inBank,of_decide_eq_true size⟩

def canon (e : Edge) : Edge := if e.1 ≤ e.2 then e else (e.2,e.1)

def pairOf (vs : List Nat) : Option Edge :=
  match vs with
  | [x,y] => some (canon (x,y))
  | _ => none

def table (p : Pattern) : List Edge :=
  (p.2.2.filterMap fun c => pairOf (outsideNeighbours p c)).dedup

theorem pair_of_some {xs : List Nat} {e : Edge} (hit : pairOf xs = some e) :
    ∃ u v,xs = [u,v] ∧ e = canon (u,v) := by
  cases xs with
  | nil => contradiction
  | cons u rest =>
    cases rest with
    | nil => contradiction
    | cons v tail =>
      cases tail with
      | nil => exact ⟨u,v,rfl,(Option.some.inj hit).symm⟩
      | cons _ _ => contradiction

theorem table_mem {p : Pattern} {e : Edge} :
    e ∈ table p ↔ ∃ c ∈ p.2.2,∃ u v,
      outsideNeighbours p c = [u,v] ∧ e = canon (u,v) := by
  constructor
  · intro used
    obtain ⟨c,live,hit⟩ := List.mem_filterMap.mp (List.mem_dedup.mp used)
    exact ⟨c,live,pair_of_some hit⟩
  · rintro ⟨c,live,u,v,eq,rfl⟩
    exact List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨c,live,by rw [eq]; rfl⟩)

theorem outside_nodup (p : Pattern) (c : Nat) : (outsideNeighbours p c).Nodup :=
  (List.nodup_dedup _).filter _

theorem table_ordered {p : Pattern} {e : Edge} (used : e ∈ table p) : e.1 < e.2 := by
  obtain ⟨c,_,a,b,eq,rfl⟩ := table_mem.mp used
  have nd := outside_nodup p c
  rw [eq] at nd
  have apart : a ≠ b := fun h => (List.nodup_cons.mp nd).1 (List.mem_singleton.mpr h)
  unfold canon
  split <;> dsimp only <;> omega

theorem allows_canon (f : Nat → Hue) (a b : Nat) (h : Hue) :
    allows f (canon (a,b)) h ↔ allows f (a,b) h := by
  unfold canon
  split
  · rfl
  · simp [allows,eq_comm,or_left_comm,or_comm]

def star (xs : List Edge) : Bool :=
  match xs with
  | [] => true
  | e :: _ => xs.all (fun r => seen r e.1) || xs.all (fun r => seen r e.2)

theorem star_exact (xs : List Edge) : star xs = true ↔ Common xs := by
  cases xs with
  | nil => simp [star,Common]
  | cons head rest =>
    simp only [star,Bool.or_eq_true_iff,List.all_eq_true,Common]
    constructor
    · rintro (first | last)
      · exact ⟨head.1,first⟩
      · exact ⟨head.2,last⟩
    · rintro ⟨v,h⟩
      rcases PairBoundary.seen_exact.mp (h head List.mem_cons_self) with rfl | rfl
      · exact .inl h
      · exact .inr h

def neutral (xs : List Edge) : Bool := decide (xs.length ≤ 2) || star xs

theorem neutral_exact {xs : List Edge} (distinct : xs.Nodup)
    (ordered : ∀ e ∈ xs,e.1 < e.2) : neutral xs = true ↔ Universal xs := by
  rw [PairBoundary.universal_iff distinct ordered]
  simp [neutral,star_exact]

theorem table_neutral_exact (p : Pattern) : neutral (table p) = true ↔ Universal (table p) :=
  neutral_exact (List.nodup_dedup _) (fun _ used => table_ordered used)

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank
