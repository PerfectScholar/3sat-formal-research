import ResidualNonGrowingPivotDirectPacketProjection
import Mathlib.Data.List.Sort

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket

open Cslib.Logic.PL
open TwoShared (arm)
open Interfaces (edgeNames)
open PropagationRepair (opposite)

set_option maxHeartbeats 2400000

def Canonical (e : Edge) : Prop :=
  e.1.1.2 = true ∧ e.1.1.1 < e.1.2.1 ∧ e.1.2.1 < e.2.1.1 ∧ e.2.1.1 < e.2.2.1

def PairUnique (b : Bank) : Prop :=
  ∀ e ∈ b, ∀ q ∈ b, ∀ u v : Nat, u ≠ v →
    u ∈ edgeNames e → v ∈ edgeNames e → u ∈ edgeNames q → v ∈ edgeNames q → e = q

theorem extracted_canonical {f : CNF Nat} {e : Edge} (used : e ∈ extract f) : Canonical e := by
  obtain ⟨r,_,listed⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  unfold fromRow at listed
  split at listed
  · next ready =>
    unfold discovered at listed
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp listed
    have basePass := (Bool.and_eq_true_iff.mp ready).2
    have increasing := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp basePass).1
    have firstPair := Bool.and_eq_true_iff.mp increasing.1
    exact ⟨firstPair.1,of_decide_eq_true firstPair.2,of_decide_eq_true increasing.2,
      of_decide_eq_true (List.mem_filter.mp hl).2⟩
  · cases listed

private theorem names_sorted {e : Edge} (h : Canonical e) : (edgeNames e).Pairwise (· < ·) := by
  obtain ⟨_,ux,xy,yz⟩ := h
  simp [edgeNames,List.pairwise_cons,ux,xy,yz,ux.trans xy,xy.trans yz,ux.trans (xy.trans yz)]

private theorem in_arm_names {e : Edge} {r : Clause Nat} (used : r ∈ arm e.1 e.2) :
    r.map Prod.fst ⊆ edgeNames e := by
  intro v hv
  simp only [arm,packet,common,other,mirrored,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.map_cons,List.map_nil,opposite,edgeNames,List.mem_cons,List.not_mem_nil,or_false] at hv ⊢ <;>
    tauto

private theorem in_arm_sorted {e : Edge} (h : Canonical e) {r : Clause Nat} (used : r ∈ arm e.1 e.2) :
    r.Pairwise (fun a b : Lit => a.1 < b.1) := by
  obtain ⟨_,ux,xy,yz⟩ := h
  simp only [arm,packet,common,other,mirrored,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [List.pairwise_cons,opposite,ux,xy,yz,ux.trans xy,xy.trans yz,ux.trans (xy.trans yz)]

private theorem exact_row {b : Bank} (shape : ∀ q ∈ b,Canonical q) {template : CNF Nat}
    (cover : covered (encode b) template = true) {r : Clause Nat} (inside : r ∈ template)
    (ordered : r.Pairwise (fun a b : Lit => a.1 < b.1)) :
    ∃ q ∈ b, r ∈ arm q.1 q.2 := by
  obtain ⟨s,hs,hm⟩ := covered_row cover inside
  obtain ⟨q,hq,inPacket⟩ := List.mem_flatMap.mp hs
  let _ : Std.Irrefl (fun a b : Lit => a.1 < b.1) := ⟨fun _ => Nat.lt_irrefl _⟩
  let _ : Std.Antisymm (fun a b : Lit => a.1 < b.1) := ⟨fun _ _ xy yx => (Nat.lt_asymm xy yx).elim⟩
  have eq : s = r := (in_arm_sorted (shape q hq) inPacket).eq_of_mem_iff ordered hm
  exact ⟨q,hq,eq ▸ inPacket⟩

set_option linter.unusedSimpArgs false in
private theorem equal_of_two_rows {e q : Edge} (form : Canonical e) (otherForm : Canonical q)
    (sameNames : edgeNames e = edgeNames q)
    (rowA : [e.1.1,e.1.2,e.2.1] ∈ arm q.1 q.2)
    (rowB : [e.1.1,e.1.2,e.2.2] ∈ arm q.1 q.2) : e = q := by
  obtain ⟨⟨⟨u,a⟩,⟨x,b⟩⟩,⟨⟨y,c⟩,⟨z,d⟩⟩⟩ := e
  obtain ⟨⟨⟨u',a'⟩,⟨x',b'⟩⟩,⟨⟨y',c'⟩,⟨z',d'⟩⟩⟩ := q
  simp only [edgeNames,List.cons.injEq,and_true] at sameNames
  obtain ⟨rfl,rfl,rfl,rfl⟩ := sameNames
  obtain ⟨rfl,ux,xy,yz⟩ := form
  obtain ⟨rfl,_,_,_⟩ := otherForm
  simp only [arm,packet,common,other,mirrored,opposite,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,Prod.mk.injEq,ux.ne,xy.ne,yz.ne,yz.ne',
    true_and,and_true,
    false_and,and_false,false_or] at rowA rowB
  simp at rowA rowB
  obtain ⟨rfl,rfl⟩ := rowA
  obtain ⟨_,rfl⟩ := rowB
  rfl

theorem extract_subset {b : Bank} (shape : ∀ q ∈ b,Canonical q) (linear : PairUnique b) :
    extract (encode b) ⊆ b := by
  intro e he
  have can := extracted_canonical he
  obtain ⟨ux,xy,yz⟩ := can.2
  have cover := extract_covered he
  obtain ⟨q,hq,first⟩ := exact_row shape cover (r := [e.1.1,e.1.2,e.2.1])
    (by simp [arm,packet,common,mirrored]) (by simp [List.pairwise_cons,ux,xy,ux.trans xy])
  obtain ⟨r,hr,second⟩ := exact_row shape cover (r := [e.1.1,e.1.2,e.2.2])
    (by simp [arm,packet,other,mirrored]) (by simp [List.pairwise_cons,ux,xy.trans yz,ux.trans (xy.trans yz)])
  have incl₁ := in_arm_names first
  have incl₂ := in_arm_names second
  have eq : q = r := linear q hq r hr _ _ ux.ne (incl₁ (by simp)) (incl₁ (by simp))
    (incl₂ (by simp)) (incl₂ (by simp))
  subst r
  have incl : edgeNames e ⊆ edgeNames q := by
    intro v hv
    simp only [edgeNames,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact incl₁ (by simp)
    · exact incl₁ (by simp)
    · exact incl₁ (by simp)
    · exact incl₂ (by simp)
  have es := names_sorted can
  have qs := names_sorted (shape q hq)
  have sub := List.sublist_of_subperm_of_pairwise (List.subperm_of_subset es.nodup incl) es qs
  have keys := sub.eq_of_length (by rfl)
  exact equal_of_two_rows can (shape q hq) keys first second ▸ hq

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.LinearPacket
