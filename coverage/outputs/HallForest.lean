
import HallSplit

/-! A complete bridge-forest certificate. Edges are listed newest first as
(child,parent). Removing a fresh leaf is exactly one Hall color split in reverse. -/
namespace CanonicalResidual.Coverage.HallForest

open Finset ChoiceCapacity.HallCore HallSplit

section Transport

variable {I J C D : Type} [DecidableEq I] [DecidableEq J] [DecidableEq C] [DecidableEq D]

def pointwiseGap {t : I → Finset C} {u : I → Finset D} (same : ∀ s, gap u s = gap t s) :
    Extension t u where
  project := id
  lift := id
  inverse _ := rfl
  gap_lift := same
  upper s := (same s).le
  below h _ := h

theorem gap_image (enc : C ↪ D) (t : I → Finset C) (s : Finset I) :
    gap (fun i => (t i).image enc) s = gap t s := by
  have eq : neighbors (fun i => (t i).image enc) s = (neighbors t s).image enc := by
    ext x
    simp only [neighbors,mem_image,mem_biUnion]
    constructor
    · rintro ⟨i,hi,y,hy,rfl⟩
      exact ⟨y,⟨i,hi,hy⟩,rfl⟩
    · rintro ⟨y,⟨i,hi,hy⟩,rfl⟩
      exact ⟨i,hi,y,hy,rfl⟩
  rw [gap,gap,eq,card_image_of_injective _ enc.injective]

def relabelColors (enc : C ↪ D) (t : I → Finset C) :
    Extension t (fun i => (t i).image enc) :=
  pointwiseGap (gap_image enc t)

def pullColors (enc : C ↪ D) (t : I → Finset C) :
    Extension (fun i => (t i).image enc) t :=
  pointwiseGap (fun s => (gap_image enc t s).symm)

theorem gap_reindex (e : I ≃ J) (u : J → Finset C) (s : Finset I) :
    gap u (s.map e.toEmbedding) = gap (u ∘ e) s := by
  have eq : neighbors u (s.map e.toEmbedding) = neighbors (u ∘ e) s := by
    ext x
    simp only [neighbors,mem_biUnion,mem_map,Function.comp_apply]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,hx⟩
      exact ⟨i,hi,hx⟩
    · rintro ⟨i,hi,hx⟩
      exact ⟨e i,⟨i,hi,rfl⟩,hx⟩
  rw [gap,gap,card_map,eq]

def reindex (e : I ≃ J) (u : J → Finset C) : Extension (u ∘ e) u where
  project S := S.map e.symm.toEmbedding
  lift s := s.map e.toEmbedding
  inverse s := by ext i; simp
  gap_lift := gap_reindex e u
  upper S := by
    have h := gap_reindex e.symm (u ∘ e) S
    simpa [Function.comp_def] using h.ge
  below := by
    intro s S h _
    intro j used
    obtain ⟨i,hi,rfl⟩ := mem_map.mp used
    simpa using h hi

end Transport

section Fresh

variable {I C : Type} [DecidableEq I] [Fintype I] [DecidableEq C]

def tag (child : C) (a : C) : Option C := if a = child then none else some a

theorem tag_injective (child : C) : Function.Injective (tag child) := by
  intro a b eq
  by_cases ha : a = child <;> by_cases hb : b = child <;> simp_all [tag]

def tagEmb (child : C) : C ↪ Option C := ⟨tag child,tag_injective child⟩

def redirect (child parent : C) (a : C) : C := if a = child then parent else a

def attach (child parent : C) (t : I → Finset C) : Option I → Finset C
  | none => {child,parent}
  | some i => t i

theorem attach_image (child parent : C) (different : child ≠ parent) (t : I → Finset C) :
    (fun (i : Option I) => ((attach child parent t) i).image (tagEmb child)) =
      expanded parent (fun i => (t i).image (tagEmb child)) := by
  funext i
  cases i
  · have eq : tagEmb child parent = some parent := by
      change tag child parent = _
      simp [tag,Ne.symm different]
    have e' : tagEmb child child = none := by change tag child child = _; simp [tag]
    simp [attach,expanded,bridge,eq,e']
  · rfl

theorem collapsed_tag (child parent : C) (t : I → Finset C) (i : I) :
    ((t i).image (tagEmb child)).image (collapse parent) = (t i).image (redirect child parent) := by
  rw [image_image]
  apply image_congr
  intro a _
  change collapse parent (tag child a) = redirect child parent a
  by_cases h : a = child <;> simp [tag,redirect,collapse,h]

def attachExtension (child parent : C) (different : child ≠ parent) (t : I → Finset C) :
    Extension (fun i => (t i).image (redirect child parent)) (attach child parent t) := by
  have e := splitExtension (fun i => (t i).image (redirect child parent))
    (fun i => (t i).image (tagEmb child)) parent (collapsed_tag child parent t)
  rw [← attach_image child parent different t] at e
  exact e.trans (pullColors (tagEmb child) (attach child parent t))

end Fresh

section Forest

variable {I C : Type} [DecidableEq I] [Fintype I] [DecidableEq C]

def Rows (I : Type) : Nat → Type
  | 0 => I
  | n+1 => Option (Rows I n)

instance rowDecidable (n : Nat) : DecidableEq (Rows I n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq I)
  | succ n prev =>
    letI := prev
    exact inferInstanceAs (DecidableEq (Option (Rows I n)))

instance rowFintype (n : Nat) : Fintype (Rows I n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype I)
  | succ n prev =>
    letI := prev
    exact inferInstanceAs (Fintype (Option (Rows I n)))

def Fresh : List (C × C) → Prop
  | [] => True
  | (child,parent)::rest => child ≠ parent ∧
      (∀ e ∈ rest, child ≠ e.1 ∧ child ≠ e.2) ∧ Fresh rest

def menus (t : I → Finset C) : (edges : List (C × C)) → Rows I edges.length → Finset C
  | [] => t
  | (child,parent)::rest => attach child parent (menus t rest)

def contracted (t : I → Finset C) : List (C × C) → I → Finset C
  | [] => t
  | (child,parent)::rest => contracted (fun i => (t i).image (redirect child parent)) rest

private theorem image_pair_fixed (child parent : C) (edge : C × C)
    (off : child ≠ edge.1 ∧ child ≠ edge.2) :
    ({edge.1,edge.2} : Finset C).image (redirect child parent) = {edge.1,edge.2} := by
  simp [redirect,Ne.symm off.1,Ne.symm off.2]

theorem redirect_menus (t : I → Finset C) (edges : List (C × C)) (child parent : C)
    (off : ∀ e ∈ edges, child ≠ e.1 ∧ child ≠ e.2) :
    (fun i => (menus t edges i).image (redirect child parent)) =
      menus (fun i => (t i).image (redirect child parent)) edges := by
  induction edges with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨x,p⟩ := e
    have other := ih (fun a ha => off a (List.mem_cons_of_mem _ ha))
    funext i
    change _ at i
    cases i with
    | none => exact image_pair_fixed child parent (x,p) (off _ List.mem_cons_self)
    | some i => exact congrFun other i

/-- The rule permits arbitrary original menus. The only connectivity data needed
are fresh leaf additions, not a matching or an assumed bound on the gap. -/
def forestExtension (t : I → Finset C) (edges : List (C × C)) (valid : Fresh edges) :
    Extension (contracted t edges) (menus t edges) := by
  induction edges generalizing t with
  | nil => exact pointwiseGap (fun _ => rfl)
  | cons edge rest ih =>
    obtain ⟨child,parent⟩ := edge
    obtain ⟨apart,off,prior⟩ := valid
    have e := attachExtension child parent apart (menus t rest)
    rw [redirect_menus t rest child parent off] at e
    exact (ih _ prior).trans e

end Forest

end CanonicalResidual.Coverage.HallForest

#print axioms CanonicalResidual.Coverage.HallForest.forestExtension
