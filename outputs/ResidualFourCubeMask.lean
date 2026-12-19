import ResidualIncidenceAutarkyNative

/-! A constant-state computation of which of four conjunctions can all be denied. -/
namespace CanonicalResidual.FourCube

abbrev Mask := Bool × Bool × Bool × Bool

def zero : Mask := (false,false,false,false)
def full : Mask := (true,true,true,true)

def join (p q : Mask) : Mask :=
  (p.1 || q.1,p.2.1 || q.2.1,p.2.2.1 || q.2.2.1,p.2.2.2 || q.2.2.2)

def allMasks : List Mask :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].flatMap fun c => [false,true].map fun d => (a,b,c,d)

theorem allMasks_complete (s : Mask) : s ∈ allMasks := by
  rcases s with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def advance (states column : List Mask) : List Mask :=
  allMasks.filter fun dst => states.any fun src => column.any fun part => join src part == dst

def run (columns : List (List Mask)) : List Mask := columns.foldl advance [zero]

theorem advance_small (states column : List Mask) : (advance states column).length ≤ 16 :=
  List.length_filter_le _ _

private theorem mem_advance {s : Mask} {states column : List Mask} :
    s ∈ advance states column ↔ ∃ a ∈ states, ∃ m ∈ column, join a m = s := by
  simp only [advance,List.mem_filter,allMasks_complete,true_and,List.any_eq_true,beq_iff_eq]

inductive Walk : List (List Mask) → Mask → Mask → Prop
  | nil (a) : Walk [] a a
  | cons {col cols a b m} : m ∈ col → Walk cols (join a m) b → Walk (col::cols) a b

private theorem fold_exact (cols : List (List Mask)) (states : List Mask) (out : Mask) :
    out ∈ cols.foldl advance states ↔ ∃ s ∈ states, Walk cols s out := by
  induction cols generalizing states with
  | nil =>
    constructor
    · intro present
      exact ⟨out,present,.nil _⟩
    · rintro ⟨s,seen,w⟩
      cases w
      exact seen
  | cons col cols ih =>
    simp only [List.foldl_cons,ih]
    constructor
    · rintro ⟨_,h,tail⟩
      obtain ⟨s,used,m,allowed,rfl⟩ := mem_advance.mp h
      exact ⟨s,used,.cons allowed tail⟩
    · rintro ⟨s,used,w⟩
      cases w with
      | cons allowed tail => exact ⟨_,mem_advance.mpr ⟨s,used,_,allowed,rfl⟩,tail⟩

theorem run_exact (cols : List (List Mask)) (out : Mask) : out ∈ run cols ↔ Walk cols zero out := by
  simp [run,fold_exact]

end CanonicalResidual.FourCube
