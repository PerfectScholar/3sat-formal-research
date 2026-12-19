import ResidualColourNeighbourhoodBoundaryNAENeutralWiresReduction
import ResidualNAESelectorMotifNative
import ResidualHornPairNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient

open Cslib.Logic.PL
open ParityReach (Edge)
open CanonicalResidual.LiteralSelector.NAEMotif (neg sameRow sameRow_eval neg_eval)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

abbrev Triple := Lit × Lit × Lit

def baseRow (t : Triple) : Row := [t.1,t.2.1,t.2.2]

def mateRow (t : Triple) : Row := [t.1,t.2.1,neg t.2.2]

def views : Row → List Triple
  | [u,v,z] => [(u,v,z),(v,z,u),(z,u,v)]
  | _ => []

def hasMatch (f : Formula) (r : Row) : Bool := f.any (fun s => sameRow s r || sameRow s (r.map neg))

def offer (f : Formula) (t : Triple) : Bool := (t.1.1 != t.2.1.1) && hasMatch f (mateRow t)

def toEdge (t : Triple) : Edge := (t.1.1,t.2.1.1,t.1.2 == t.2.1.2)

def edges (f : Formula) : List Edge := (((f.flatMap views).filter (offer f)).map toEdge).dedup

private theorem same_row_self (r : Row) : sameRow r r = true := by simp [sameRow,List.all_eq_true]

private theorem mix_neg (a : Nat → Bool) (r : Row) : Mix a (r.map neg) ↔ Mix a r := by
  have flip (b : Nat → Bool) : Clause.eval b (r.map neg) = r.eval (fun x => !(b x)) := by
    induction r with
    | nil => rfl
    | cons l tail ih =>
      simp only [List.map_cons,Clause.eval_cons,neg_eval,Literal.eval_complement,ih]
  simp only [Mix,flip,Bool.not_not]
  exact and_comm

theorem matches_mix {f : Formula} {r : Row} {a : Nat → Bool}
    (found : hasMatch f r = true) (model : f.evalNAE a = true) : Mix a r := by
  obtain ⟨s,used,test⟩ := List.any_eq_true.mp found
  have src := (models_iff ..).mp model s used
  have same (t : Row) (ok : sameRow s t = true) : Mix a t :=
    ⟨(sameRow_eval ok a).symm.trans src.1,(sameRow_eval ok (fun x => !(a x))).symm.trans src.2⟩
  have either : sameRow s r = true ∨ sameRow s (r.map neg) = true := by simpa using test
  rcases either with plain | inverted
  · exact same r plain
  · exact (mix_neg a r).mp (same (r.map neg) inverted)

theorem view_perm {r : Row} {t : Triple} (used : t ∈ views r) : (baseRow t).Perm r := by
  rcases r with _ | ⟨u,_ | ⟨v,_ | ⟨z,_ | ⟨more,tail⟩⟩⟩⟩
  all_goals try contradiction
  simp only [views,List.mem_cons,List.mem_nil_iff,or_false] at used
  rcases used with rfl | rfl | rfl
  · exact List.Perm.refl _
  · exact (List.Perm.cons v (.swap u z [])).trans (.swap u v [z])
  · exact (List.Perm.swap u z [v]).trans (.cons u (.swap v z []))

private theorem mix_perm {r s : Row} (same : r.Perm s) (a : Nat → Bool) : Mix a r ↔ Mix a s := by
  simp only [Mix,Clause.eval_eq_true_iff,same.mem_iff]

theorem mate_literals {a : Nat → Bool} {t : Triple}
    (first : Mix a (baseRow t)) (second : Mix a (mateRow t)) : t.1.eval a ≠ t.2.1.eval a := by
  simp only [Mix,baseRow,mateRow,Clause.eval_cons,Clause.eval_nil,
    Bool.or_false,Literal.eval_complement,neg_eval] at first second
  cases u : t.1.eval a <;> cases v : t.2.1.eval a <;> cases z : t.2.2.eval a <;> simp_all

theorem edge_parity {a : Nat → Bool} (t : Triple) :
    ((a (toEdge t).1 ^^ a (toEdge t).2.1) = (toEdge t).2.2) ↔ t.1.eval a ≠ t.2.1.eval a := by
  rcases t with ⟨⟨x,p⟩,⟨y,q⟩,z⟩
  cases p <;> cases q <;> cases hx : a x <;> cases hy : a y <;> simp [toEdge,Literal.eval,hx,hy]

private theorem edge_record {f : Formula} {e : Edge} (used : e ∈ edges f) :
    ∃ r ∈ f, ∃ t ∈ views r, offer f t = true ∧ toEdge t = e := by
  obtain ⟨t,fromFilter,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
  obtain ⟨fromRows,check⟩ := List.mem_filter.mp fromFilter
  obtain ⟨r,src,placed⟩ := List.mem_flatMap.mp fromRows
  exact ⟨r,src,t,placed,check,rfl⟩

theorem edges_sound {f : Formula} {a : Nat → Bool} (model : f.evalNAE a = true) :
    ∀ e ∈ edges f, (a e.1 ^^ a e.2.1) = e.2.2 := by
  intro e used
  obtain ⟨r,src,t,offerUsed,good,rfl⟩ := edge_record used
  have left := (mix_perm (view_perm offerUsed) a).mpr ((models_iff ..).mp model r src)
  have right := matches_mix (Bool.and_eq_true_iff.mp good).2 model
  exact (edge_parity t).mpr (mate_literals left right)

theorem edges_live {f : Formula} {e : Edge} (used : e ∈ edges f) :
    e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars ∧ e.1 ≠ e.2.1 := by
  obtain ⟨r,src,t,placed,good,rfl⟩ := edge_record used
  have one : t.1 ∈ r := (view_perm placed).mem_iff.mp (by simp [baseRow])
  have two : t.2.1 ∈ r := (view_perm placed).mem_iff.mp (by simp [baseRow])
  exact ⟨CNF.mem_vars.mpr ⟨r,src,t.1.2,one⟩,CNF.mem_vars.mpr ⟨r,src,t.2.1.2,two⟩,
    bne_iff_ne.mp (Bool.and_eq_true_iff.mp good).1⟩

theorem edge_of_rows {f : Formula} {t : Triple} (apart : t.1.1 ≠ t.2.1.1)
    (first : baseRow t ∈ f) (second : mateRow t ∈ f) : toEdge t ∈ edges f := by
  have listed : t ∈ views (baseRow t) := by cases t; simp [baseRow,views]
  have matchMate : hasMatch f (mateRow t) = true :=
    List.any_eq_true.mpr ⟨_,second,by simp [same_row_self]⟩
  have good : offer f t = true := Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr apart,matchMate⟩
  exact List.mem_dedup.mpr (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨_,first,listed⟩,good⟩))

theorem wire_edge {f : Formula} {u v z : Nat} (apart : u ≠ v) (both : wire u v z ⊆ f) :
    (u,v,false) ∈ edges f := by
  have found := edge_of_rows (f := f) (t := ((u,true),(v,false),(z,true))) apart
    (both (by simp [baseRow,wire])) (both (by simp [mateRow,neg,wire]))
  exact found

#print axioms edges_sound
#print axioms edges_live
#print axioms wire_edge

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient
