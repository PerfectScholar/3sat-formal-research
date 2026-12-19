import ResidualFanoCatalogSharedRows

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Projection (packet)

set_option maxHeartbeats 2350000
set_option maxRecDepth 7000

abbrev Core := Triple × Nat
abbrev Ports := List Nat × List Nat × List Nat
abbrev Bank := Core × Ports
abbrev Opposite := Pair × Pair

def firstEdges (k : Core) : Opposite := ((k.1.1,k.1.2.1),(k.1.2.2,k.2))
def secondEdges (k : Core) : Opposite := ((k.1.1,k.1.2.2),(k.1.2.1,k.2))
def thirdEdges (k : Core) : Opposite := ((k.1.1,k.2),(k.1.2.1,k.1.2.2))

def site (k : Core) (ports : Triple) : Site := (k.1,k.2,ports)

def rowPair (p : Nat × Opposite) : Rows :=
  [[p.1,p.2.1.1,p.2.1.2],[p.1,p.2.2.1,p.2.2.2]]

def pairRows (p : Nat × Opposite) : CNF Nat := encodeRows (rowPair p)

def column (q : Opposite × List Nat) : CNF Nat :=
  q.2.flatMap fun p => pairRows (p,q.1)

def region (q : Bank) : CNF Nat :=
  column (firstEdges q.1,q.2.1) ++ column (secondEdges q.1,q.2.2.1) ++
    column (thirdEdges q.1,q.2.2.2)

def active (p : Ports) : Bool := !(p.1.isEmpty || p.2.1.isEmpty || p.2.2.isEmpty)

def root (p : Ports) : Nat := p.1.headD 0

def links (q : Nat × Ports) : CNF Nat :=
  (q.2.1 ++ q.2.2.1 ++ q.2.2.2).flatMap (Overlap.link q.1)

def folded (q : Bank) : CNF Nat :=
  links (root q.2,q.2) ++ packet (site q.1 (root q.2,root q.2,root q.2))

theorem packet_split (k : Core) (u v w : Nat) :
    packet (site k (u,v,w)) =
      pairRows (u,firstEdges k) ++ pairRows (v,secondEdges k) ++ pairRows (w,thirdEdges k) := by
  rfl

theorem active_iff (p : Ports) :
    active p = true ↔ p.1 ≠ [] ∧ p.2.1 ≠ [] ∧ p.2.2 ≠ [] := by
  obtain ⟨U,V,W⟩ := p
  cases U <;> cases V <;> cases W <;> simp [active]

private theorem root_mem {p : Ports} (good : active p = true) : root p ∈ p.1 := by
  have nonempty := ((active_iff p).mp good).1
  unfold root
  cases names : p.1 <;> simp_all

private theorem exists_mem {xs : List Nat} (nonempty : xs ≠ []) : ∃ x,x ∈ xs := by
  cases xs with
  | nil => exact (nonempty rfl).elim
  | cons x xs => exact ⟨x,by simp⟩

theorem region_packets {k : Core} {p : Ports} (good : active p = true) (a : Nat → Bool) :
    (region (k,p)).eval a = true ↔
      ∀ u ∈ p.1,∀ v ∈ p.2.1,∀ w ∈ p.2.2,(packet (site k (u,v,w))).eval a = true := by
  obtain ⟨_,nonemptyV,nonemptyW⟩ := (active_iff p).mp good
  obtain ⟨v0,hv0⟩ := exists_mem nonemptyV
  obtain ⟨w0,hw0⟩ := exists_mem nonemptyW
  have hu0 := root_mem good
  simp only [region,column,packet_split,CNF.eval_append,Bool.and_eq_true,CNF.eval_flatMap_eq_true_iff]
  constructor
  · rintro ⟨⟨U,V⟩,W⟩ u hu v hv w hw
    exact ⟨⟨U u hu,V v hv⟩,W w hw⟩
  · intro all
    exact ⟨⟨fun u hu => (all u hu v0 hv0 w0 hw0).1.1,
      fun v hv => (all (root p) hu0 v hv w0 hw0).1.2⟩,
      fun w hw => (all (root p) hu0 v0 hv0 w hw).2⟩

private theorem pairRows_eval {k : Opposite} {p q : Nat} {a : Nat → Bool}
    (same : a p = a q) : (pairRows (p,k)).eval a = (pairRows (q,k)).eval a := by
  obtain ⟨⟨x,y⟩,z,t⟩ := k
  simp [pairRows,rowPair,encodeRows,signs,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,
    Literal.eval,same]

theorem fold_exact {k : Core} {p : Ports} (good : active p = true) (a : Nat → Bool) :
    (folded (k,p)).eval a = true ↔ (region (k,p)).eval a = true := by
  let u0 := root p
  have hu0 : u0 ∈ p.1 := root_mem good
  obtain ⟨_,nonemptyV,nonemptyW⟩ := (active_iff p).mp good
  obtain ⟨v0,hv0⟩ := exists_mem nonemptyV
  obtain ⟨w0,hw0⟩ := exists_mem nonemptyW
  rw [region_packets good]
  change ((links (u0,p) ++ packet (site k (u0,u0,u0))).eval a = true) ↔ _
  simp only [CNF.eval_append,Bool.and_eq_true,links,CNF.eval_flatMap_eq_true_iff,link_exact,List.mem_append]
  constructor
  · rintro ⟨equalities,representative⟩ u hu v hv w hw
    have au := equalities u (Or.inl (Or.inl hu))
    have av := equalities v (Or.inl (Or.inr hv))
    have aw := equalities w (Or.inr hw)
    simp only [packet_split,CNF.eval_append,Bool.and_eq_true] at representative ⊢
    rwa [pairRows_eval au.symm,pairRows_eval av.symm,pairRows_eval aw.symm]
  · intro all
    have V (v : Nat) (hv : v ∈ p.2.1) : a u0 = a v :=
      ((Projection.equations_exact _ a).mp ((packet_pairs _ a).mp (all u0 hu0 v hv w0 hw0)).1).1
    have W (w : Nat) (hw : w ∈ p.2.2) : a u0 = a w :=
      ((Projection.equations_exact _ a).mp ((packet_pairs _ a).mp (all u0 hu0 v0 hv0 w hw)).1).2
    refine ⟨?_,?_⟩
    · intro t used
      rcases used with (ht | ht) | ht
      · have tie :=
          ((Projection.equations_exact _ a).mp ((packet_pairs _ a).mp (all t ht v0 hv0 w0 hw0)).1).1
        exact (V v0 hv0).trans tie.symm
      · exact V t ht
      · exact W t ht
    · have one := all u0 hu0 v0 hv0 w0 hw0
      simp only [packet_split,CNF.eval_append,Bool.and_eq_true] at one ⊢
      rw [pairRows_eval (V v0 hv0).symm,pairRows_eval (W w0 hw0).symm] at one
      exact one

private theorem link_length (p q : Nat) : (Overlap.link p q).length ≤ 2 := by
  unfold Overlap.link
  split <;> simp [ProjectionWidth.CommonQuotient.rows]

theorem folded_size (k : Core) (p : Ports) :
    (folded (k,p)).length ≤ 12 + 2 * (p.1.length + p.2.1.length + p.2.2.length) := by
  have count (ys : List Nat) :
      (ys.flatMap (Overlap.link (root p))).length ≤ 2 * ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have one := link_length (root p) y
      omega
  have one := count (p.1 ++ p.2.1 ++ p.2.2)
  have size : (packet (site k (root p,root p,root p))).length = 12 := rfl
  simp only [folded,links,List.length_append,size] at one ⊢
  omega

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle
