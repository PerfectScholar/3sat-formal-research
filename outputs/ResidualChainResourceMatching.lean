import ResidualChainMatchingNative
import Mathlib.Data.List.Forall2

/-! Recover resource classes from the binary collisions of extracted chain demands. -/
namespace CanonicalResidual.ChainMatching.Resources

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open SemanticSupport.ChoiceMatching (at_zip read_zip)

set_option maxHeartbeats 480000

def negativePair : Clause Nat → Bool
  | [(x,false),(y,false)] => x != y
  | _ => false

def collisionTable (f : CNF Nat) : CNF Nat := f.filter negativePair

def positiveRows (ds : Demands) : CNF Nat := ds.map (List.map fun x => (x,true))

def project (f : CNF Nat) (ds : Demands) : CNF Nat := collisionTable f ++ positiveRows ds

theorem table_row {f : CNF Nat} {r : Clause Nat} (used : r ∈ collisionTable f) :
    ∃ x y : Nat,x ≠ y ∧ r = [(x,false),(y,false)] := by
  have shape := (List.mem_filter.mp used).2
  rcases r with _ | ⟨⟨x,b⟩,_ | ⟨⟨y,c⟩,_ | ⟨l,ls⟩⟩⟩
  · contradiction
  · cases b <;> contradiction
  · cases b <;> cases c
    · exact ⟨x,y,bne_iff_ne.mp shape,rfl⟩
    · contradiction
    · contradiction
    · contradiction
  · cases b <;> cases c <;> contradiction

private theorem table_clash {f : CNF Nat} {x y : Nat} (blocked : clash (collisionTable f) x y = true) :
    BinaryAffine.blocked (collisionTable f) [(x,true),(y,true)] = true := by
  apply List.any_eq_true.mpr
  rcases Bool.or_eq_true_iff.mp blocked with forward | reverse
  · exact ⟨_,List.contains_iff_mem.mp forward,by simp [Unate.flip]⟩
  · exact ⟨_,List.contains_iff_mem.mp reverse,by simp [Unate.flip]⟩

private theorem clash_of_blocked {f : CNF Nat} {x y : Nat}
    (blocked : BinaryAffine.blocked (collisionTable f) [(x,true),(y,true)] = true) :
    clash (collisionTable f) x y = true := by
  obtain ⟨r,used,hits⟩ := List.any_eq_true.mp blocked
  obtain ⟨u,v,distinct,rfl⟩ := table_row used
  have uHere := List.contains_iff_mem.mp (List.all_eq_true.mp hits (u,false) (by simp))
  have vHere := List.contains_iff_mem.mp (List.all_eq_true.mp hits (v,false) (by simp))
  simp only [Unate.flip,Bool.not_false,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,and_true] at uHere vHere
  rcases uHere with eq | eq <;> rcases vHere with eq' | eq'
  · exact (distinct (eq.trans eq'.symm)).elim
  · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr (eq ▸ eq' ▸ used)))
  · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (eq ▸ eq' ▸ used)))
  · exact (distinct (eq.trans eq'.symm)).elim

theorem table_compatible (f : CNF Nat) (x y : Nat) :
    ChoicePath.compatible (collisionTable f) (x,true) (y,true) = !clash (collisionTable f) x y := by
  unfold ChoicePath.compatible
  apply congrArg Bool.not
  exact Bool.eq_iff_iff.mpr ⟨clash_of_blocked,table_clash⟩

private theorem compatible_of_model {table : CNF Nat} {a : Nat → Bool} {x y : Literal Nat}
    (model : table.eval a = true) (hx : a x.1 = x.2) (hy : a y.1 = y.2) :
    ChoicePath.compatible table x y = true := by
  apply (Iff.of_eq (Bool.not_eq_true' _)).mpr
  apply Bool.eq_false_of_not_eq_true
  intro bad
  obtain ⟨r,hr,used⟩ := List.any_eq_true.mp bad
  have missed : BoundaryStates.Fits a (r.map Unate.flip) := by
    intro l hl
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hl
    have on := List.contains_iff_mem.mp (List.all_eq_true.mp used p hp)
    rcases List.mem_cons.mp on with eq | later
    · simpa only [eq] using hx
    · have eq := List.mem_singleton.mp later
      simpa only [eq] using hy
  exact Bool.false_ne_true (((BinaryAffine.pins_miss r a).mp missed).symm.trans
    ((CNF.eval_eq_true_iff ..).mp model _ hr))

theorem positive_sign {ds : Demands} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ positiveRows ds) (hl : l ∈ r) : l.2 = true := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  rfl

theorem positiveRows_eval {ds : Demands} (a : Nat → Bool) :
    (positiveRows ds).eval a = true ↔ ∀ xs ∈ ds,∃ x ∈ xs,a x = true := by
  constructor
  · intro rows xs used
    have clause := (CNF.eval_eq_true_iff ..).mp rows _ (List.mem_map_of_mem (f := List.map fun x => (x,true)) used)
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp clause
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hl
    exact ⟨x,hx,on⟩
  · intro rows
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨xs,used,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,on⟩ := rows xs used
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(x,true),List.mem_map_of_mem hx,on⟩

private theorem model_of_assignment {table rows : CNF Nat} {a : Nat → Bool}
    (safe : table.eval a = true) (covers : rows.eval a = true) :
    ChoicePair.Model (rows.zipIdx,ChoicePair.initialRelation table (ChoicePair.options rows.zipIdx)) := by
  classical
  have existsPick (i : Nat) (hi : i < rows.length) :
      ∃ l : Literal Nat,l ∈ rows[i] ∧ a l.1 = l.2 :=
    (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp covers _ (List.getElem_mem hi))
  let picks (i : Nat) := if hi : i < rows.length then Classical.choose (existsPick i hi) else (0,false)
  have fit (d : ChoicePair.Domain) (hd : d ∈ rows.zipIdx) :
      picks d.2 ∈ d.1 ∧ a (picks d.2).1 = (picks d.2).2 := by
    obtain ⟨hi,eq⟩ := read_zip hd
    rw [← eq]
    simpa only [picks,dite_eq_left hi] using Classical.choose_spec (existsPick d.2 hi)
  refine ⟨picks,fun d hd => (fit d hd).1,?_⟩
  intro p hp q hq _
  exact (ChoicePair.allowed_initialized ..).mpr
    ⟨ChoicePair.offer_mem hp (fit p hp).1,ChoicePair.offer_mem hq (fit q hq).1,
      compatible_of_model safe (fit p hp).2 (fit q hq).2⟩

theorem project_exact (f : CNF Nat) (ds : Demands) :
    (project f ds).Satisfiable ↔ ChoicePair.Model
      ((positiveRows ds).zipIdx,ChoicePair.initialRelation (collisionTable f) (ChoicePair.options (positiveRows ds).zipIdx)) := by
  let rows := positiveRows ds
  constructor
  · rintro ⟨a,yes⟩
    rw [project,CNF.eval_append,Bool.and_eq_true] at yes
    exact model_of_assignment yes.1 yes.2
  · rintro ⟨pick,used,safe⟩
    let acc := (rows.zipIdx.map fun d => pick d.2)
    let a : Nat → Bool := fun x => acc.contains (x,true)
    refine ⟨a,?_⟩
    rw [project,CNF.eval_append,Bool.and_eq_true]
    constructor
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨x,y,distinct,rfl⟩ := table_row hr
      apply Bool.eq_true_of_not_eq_false
      intro no
      have hx := (Clause.eval_eq_false_iff ..).mp no (x,false) (by simp)
      have hy := (Clause.eval_eq_false_iff ..).mp no (y,false) (by simp)
      obtain ⟨p,hp,px⟩ := List.mem_map.mp (List.contains_iff_mem.mp hx)
      obtain ⟨q,hq,qy⟩ := List.mem_map.mp (List.contains_iff_mem.mp hy)
      have apart : p.2 ≠ q.2 := by
        intro eq
        have same : (x,true) = (y,true) := px.symm.trans (eq.symm ▸ qy)
        exact distinct (congrArg Prod.fst same)
      have passes := ((ChoicePair.allowed_initialized ..).mp (safe p hp q hq apart)).2.2
      rw [ChoicePair.offer,ChoicePair.offer,px,qy,table_compatible] at passes
      have clashes : clash (collisionTable f) x y = true :=
        Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr hr))
      simp [clashes] at passes
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
      have d := at_zip rows ⟨i,hi⟩
      have live := used _ d
      have pos := positive_sign (List.getElem_mem hi) live
      have definite : pick i = ((pick i).1,true) := Prod.ext rfl pos
      refine (Clause.eval_eq_true_iff ..).mpr ⟨pick i,live,?_⟩
      rw [pos]
      exact List.contains_iff_mem.mpr (definite ▸ List.mem_map_of_mem (f := fun d => pick d.2) d)

def attempt (f : CNF Nat) (ds : Demands) : Option Bool :=
  SemanticSupport.ChoiceMatching.attempt (collisionTable f) (positiveRows ds)

theorem attempt_exact {f : CNF Nat} {ds : Demands} {b : Bool} (hit : attempt f ds = some b) :
    b = true ↔ (project f ds).Satisfiable :=
  (SemanticSupport.ChoiceMatching.attempt_exact hit).trans (project_exact f ds).symm

theorem project_model {f : CNF Nat} {a : Nat → Bool} (yes : f.eval a = true) :
    (project f (demands f)).eval a = true := by
  rw [project,CNF.eval_append,Bool.and_eq_true]
  refine ⟨(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp yes _ (List.mem_filter.mp hr).1,?_⟩
  exact (positiveRows_eval a).mpr (demands_sound yes)

attribute [local irreducible] demands attempt in
def reject (f : CNF Nat) : Bool := attempt f (demands f) == some false

theorem reject_sound {f : CNF Nat} (hit : reject f = true) : ¬ f.Satisfiable := by
  change (attempt f (demands f) == some false) = true at hit
  rintro ⟨a,yes⟩
  exact Bool.false_ne_true ((attempt_exact (beq_iff_eq.mp hit)).mpr ⟨a,project_model yes⟩)

end CanonicalResidual.ChainMatching.Resources
