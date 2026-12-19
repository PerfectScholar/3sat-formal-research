import ResidualConditionalPartitionAffineMergeNative
import ResidualSignedAffineStampsNative

/-! Read the maximal signed pair relations from one affine elimination tape.
The recovered phase is used only after checking the original rows on it. -/
namespace CanonicalResidual.ConditionalPartitionParity.Recovery

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SignedAffineStamps
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 9000
set_option maxHeartbeats 2100000

abbrev Request := (Nat × Bool) × Board

def pinned (p : Request) : Board := ⟨[p.1.1],p.1.2⟩ :: p.2

theorem pinned_exact (p : Request) (a : Assignment) :
    (pinned p).Holds a ↔ a p.1.1 = p.1.2 ∧ p.2.Holds a := by
  simp [pinned,AffineSystem.Holds,AffineEquation.Holds]

def decodeCell (es : Stamps) (e : Stamp) : Cell :=
  let r := representative es e
  (e.1,r.1,e.2.rhs != r.2.rhs)

def cells (p : Request) : List Cell :=
  let es := (analyze (pinned p)).2
  (es.filter fun e => e.1 != p.1.1).map (decodeCell es)

def chart (p : Request) : Chart := (p.1.1,p.1.2,cells p)

def Model (c : Chart) (a : Assignment) : Prop := ∃ bits : Tag → Bool,a = point c bits

def recover (p : Request) : Option (List Cell) :=
  let c := chart p
  if (pinned p).all (localTest c) then some c.2.2 else none

private def rowAt (p : Request) (v : Nat) : Stamp :=
  stamp (certificate (pinned p)).1 (XORSAT.labels (pinned p)) v

private def basis (p : Request) : Stamps := (analyze (pinned p)).2

private theorem in_stamps {p : Request} {v : Nat} (used : v ∈ XORSAT.labels (pinned p)) :
    rowAt p v ∈ basis p := List.mem_map_of_mem used

private theorem cell_mem {p : Request} {c : Cell} :
    c ∈ cells p ↔ ∃ v ∈ XORSAT.labels (pinned p),
      v ≠ p.1.1 ∧ decodeCell (basis p) (rowAt p v) = c := by
  simp only [cells,List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨e,⟨used,away⟩,rfl⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp
      (show e ∈ stamps (pinned p) (certificate (pinned p)).1 from used)
    exact ⟨v,hv,away,rfl⟩
  · rintro ⟨v,used,away,rfl⟩
    exact ⟨rowAt p v,⟨in_stamps used,away⟩,rfl⟩

private theorem cell_first {p : Request} {v : Nat} :
    (decodeCell (basis p) (rowAt p v)).1 = v := rfl

private theorem lookup_some {p : Request} {v : Nat} {c : Cell}
    (found : lookup (chart p) v = some c) :
    v ∈ XORSAT.labels (pinned p) ∧ v ≠ p.1.1 ∧ c = decodeCell (basis p) (rowAt p v) := by
  have h : (cells p).find? (fun w => w.1 == v) = some c := found
  have key : c.1 = v := beq_iff_eq.mp (List.find?_some (p := fun w : Cell => w.1 == v) h)
  obtain ⟨w,used,away,exactCell⟩ := cell_mem.mp (List.mem_of_find?_eq_some h)
  have fixed : w = v := (congrArg Prod.fst exactCell).trans key
  subst w
  exact ⟨used,away,exactCell.symm⟩

private theorem lookup_exact {p : Request} {v : Nat}
    (used : v ∈ XORSAT.labels (pinned p)) (away : v ≠ p.1.1) :
    lookup (chart p) v = some (decodeCell (basis p) (rowAt p v)) := by
  cases found : lookup (chart p) v with
  | none =>
    have on : decodeCell (basis p) (rowAt p v) ∈ cells p := cell_mem.mpr ⟨v,used,away,rfl⟩
    have h : (cells p).find? (fun w => w.1 == v) = none := found
    have miss := List.find?_eq_none.mp h _ on
    simp [cell_first] at miss
  | some c => exact congrArg some (lookup_some found).2.2

private theorem representative_read {p : Request} {a : Assignment}
    (model : (pinned p).Holds a) {v : Nat} (used : v ∈ XORSAT.labels (pinned p)) :
    a v = signedValue (a (decodeCell (basis p) (rowAt p v)).2.1)
      (decodeCell (basis p) (rowAt p v)).2.2 := by
  have live : (certificate (pinned p)).2 = true :=
    (analyze_live (pinned p)).mpr ⟨a,model⟩
  have facts := representative_spec (in_stamps used)
  obtain ⟨w,hw,hit⟩ := List.mem_map.mp
    (show representative (basis p) (rowAt p v) ∈ stamps (pinned p) (certificate (pinned p)).1
      from facts.1)
  have read : (rowAt p w) = representative (basis p) (rowAt p v) := hit
  have co : (rowAt p v).2.coeffs = (rowAt p w).2.coeffs :=
    facts.2.symm.trans (congrArg (fun e : Stamp => e.2.coeffs) read.symm)
  unfold decodeCell
  rw [← read]
  unfold rowAt
  exact ((related_exact (pinned p) live used hw _).mpr ⟨co,rfl⟩) a model

private theorem signed_eq (b c : Bool) : signedValue b c = (b ^^ c) := by
  cases b <;> cases c <;> rfl

private theorem xor_eq (x y b : Bool) : ((x ^^ y) = b) ↔ x = signedValue y b := by
  cases x <;> cases y <;> cases b <;> decide

theorem chart_contains {p : Request} {a : Assignment} (model : (pinned p).Holds a) :
    Model (chart p) a := by
  refine ⟨fun k => a k.2,?_⟩
  funext v
  by_cases guard : v = p.1.1
  · subst v
    exact ((pinned_exact ..).mp model).1.trans (by simp [point,shift,moving,base,chart])
  · have free : moving (chart p) v = true := by simp [moving,chart,guard]
    have off : (v == (chart p).1) = false := beq_false_of_ne guard
    unfold point shift
    rw [free,Bool.true_and,base,ite_eq_right (by simp [off])]
    cases found : lookup (chart p) v with
    | none => simp [classAt,signal,found]
    | some c =>
      obtain ⟨used,_,h⟩ := lookup_some found
      simpa [classAt,signal,found,h,signed_eq,Bool.xor_comm] using representative_read model used

theorem chart_covers_pair {p : Request} (live : XORSAT.Satisfiable (pinned p))
    {u v : Nat} (ug : u ≠ p.1.1) (vg : v ≠ p.1.1)
    (ul : u ∈ XORSAT.labels (pinned p)) (vl : v ∈ XORSAT.labels (pinned p))
    {rhs : Bool} (law : ∀ a : Assignment,(pinned p).Holds a → (a u ^^ a v) = rhs)
    {a : Assignment} (model : Model (chart p) a) : (a u ^^ a v) = rhs := by
  have liveTape : (certificate (pinned p)).2 = true := (analyze_live (pinned p)).mpr live
  obtain ⟨matchCoeffs,sign⟩ := (related_exact (pinned p) liveTape ul vl rhs).mp
    (fun a on => (xor_eq ..).mp (law a on))
  change (rowAt p u).2.coeffs = (rowAt p v).2.coeffs at matchCoeffs
  change rhs = ((rowAt p u).2.rhs != (rowAt p v).2.rhs) at sign
  have same := representative_same (in_stamps ul) matchCoeffs
  obtain ⟨bits,rfl⟩ := model
  have read {w : Nat} (used : w ∈ XORSAT.labels (pinned p)) (away : w ≠ p.1.1) :
      point (chart p) bits w =
        (((rowAt p w).2.rhs != (representative (basis p) (rowAt p w)).2.rhs) ^^
          bits (true,(representative (basis p) (rowAt p w)).1)) := by
    have off : (w == (chart p).1) = false := beq_false_of_ne away
    have found := lookup_exact used away
    unfold point shift moving base classAt signal
    simp only [found,off,Bool.false_eq_true,ite_false,Bool.not_false,Bool.true_and,decodeCell]
  rw [read ul ug,read vl vg,← same,sign]
  cases (rowAt p u).2.rhs <;> cases (rowAt p v).2.rhs <;>
    cases (representative (basis p) (rowAt p u)).2.rhs <;>
    cases bits (true,(representative (basis p) (rowAt p u)).1) <;> decide

theorem recover_exact {p : Request} {out : List Cell} (hit : recover p = some out) (a : Assignment) :
    (pinned p).Holds a ↔ Model (p.1.1,p.1.2,out) a := by
  change (if (pinned p).all (localTest (chart p)) then some (cells p) else none) = some out at hit
  split at hit
  · rename_i ready
    obtain rfl := Option.some.inj hit
    refine ⟨chart_contains,?_⟩
    rintro ⟨bits,rfl⟩ e used
    exact ((localTest_exact ..).mp (List.all_eq_true.mp ready e used)) bits
  · cases hit

end CanonicalResidual.ConditionalPartitionParity.Recovery
