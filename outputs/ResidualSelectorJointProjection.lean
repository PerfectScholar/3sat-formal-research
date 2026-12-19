import ResidualAffinePropagationBarrier

/-! Exact projection for any retained subset of the links of the selector reduction. -/
namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineDenialFusion (Query)

abbrev Bits := Bool × Bool × Bool
abbrev Mask := List Bits
abbrev Input := CNF Nat × Mask

def flags (m : Mask) (i : Nat) : Bits := m.getD i (false,false,false)

def full (b : Bits) : Bool := b.1 && b.2.1 && b.2.2

def localLinks (p : Clause Nat × Nat) (b : Bits) : CNF Nat :=
  (if b.1 then [link p 0] else []) ++ (if b.2.1 then [link p 1] else []) ++ (if b.2.2 then [link p 2] else [])

def query (q : Input) : Query := ((encode q.1).1,q.1.zipIdx.flatMap fun p => localLinks p (flags q.2 p.2))

def source (q : Input) : CNF Nat := (q.1.zipIdx.filter fun p => full (flags q.2 p.2)).map Prod.fst

def enabled (a : Assignment) (c : Clause Nat) (b : Bits) : Bits :=
  (!b.1 || (pickLiteral c 0).eval a,!b.2.1 || (pickLiteral c 1).eval a,!b.2.2 || (pickLiteral c 2).eval a)

def selectName (a : Assignment) (triples : Nat → Bits) : Assignment := fun v =>
  match v % 4 with
  | 0 => a (v/4-1)
  | 1 => (triples (v/4)).1
  | 2 => (triples (v/4)).2.1
  | _ => (triples (v/4)).2.2

theorem selectName_original (a : Assignment) (t : Nat → Bits) : selectName a t ∘ original = a := by
  funext v
  have residue : original v % 4 = 0 := by unfold original; omega
  have index : original v / 4 - 1 = v := by unfold original; omega
  simp [selectName,Function.comp_apply,residue,index]

theorem selectName_selectors (a : Assignment) (t : Nat → Bits) (i : Nat) :
    (selectName a t (selector i 0),selectName a t (selector i 1),selectName a t (selector i 2)) = t i := by
  have m₀ : selector i 0 % 4 = 1 := by unfold selector; omega
  have m₁ : selector i 1 % 4 = 2 := by unfold selector; omega
  have m₂ : selector i 2 % 4 = 3 := by unfold selector; omega
  have index (k : Nat) (bound : k ≤ 2) : selector i k / 4 = i := by unfold selector; omega
  simp only [selectName,m₀,m₁,m₂,index 0 (by decide),index 1 (by decide),index 2 (by decide)]

def read (b : Assignment) (i : Nat) : Bits := (b (selector i 0),b (selector i 1),b (selector i 2))

def localModel (a : Assignment) (p : Clause Nat × Nat) (mask : Bits) (r : Bits) : Prop :=
  let ok := enabled a p.1 mask
  Research.SelectorConstraints ok.1 ok.2.1 ok.2.2 r.1 r.2.1 r.2.2

theorem local_exact (b : Assignment) (p : Clause Nat × Nat) (mask : Bits) :
    (row p.2).Holds b ∧ (localLinks p mask).eval b = true ↔ localModel (b ∘ original) p mask (read b p.2) := by
  rcases mask with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;>
    simp [localModel,Research.SelectorConstraints,localLinks,enabled,read,row_eval,link_eval,CNF.eval_cons]

theorem query_exact (q : Input) (b : Assignment) : AffineUnitPropagation.Holds (query q) b ↔
    ∀ p ∈ q.1.zipIdx, localModel (b ∘ original) p (flags q.2 p.2) (read b p.2) := by
  have board : (query q).1.Holds b ↔ ∀ p ∈ q.1.zipIdx, (row p.2).Holds b := by
    simp only [query,encode,AffineSystem.Holds,List.forall_mem_map]
  have links : (query q).2.eval b = true ↔ ∀ p ∈ q.1.zipIdx, (localLinks p (flags q.2 p.2)).eval b = true := by
    simp only [query,CNF.eval_eq_true_iff,List.forall_mem_flatMap]
  rw [AffineUnitPropagation.Holds,board,links]
  constructor
  · intro h p hp
    exact (local_exact b p _).mp ⟨h.1 p hp,h.2 p hp⟩
  · intro h
    exact ⟨fun p hp => ((local_exact b p _).mpr (h p hp)).1,fun p hp => ((local_exact b p _).mpr (h p hp)).2⟩

private theorem enabled_exact (a : Assignment) (c : Clause Nat) (mark : Bits)
    (valid : 0 < c.length ∧ c.length ≤ 3) :
    let e := enabled a c mark
    (e.1 = true ∨ e.2.1 = true ∨ e.2.2 = true) ↔ (full mark = true → c.eval a = true) := by
  dsimp only
  rw [pick_exact a valid.1 valid.2]
  rcases mark with ⟨u,v,w⟩
  cases u <;> cases v <;> cases w <;> simp [enabled,full,Bool.or_eq_true,or_assoc]

private theorem source_exact (q : Input) (a : Assignment) : (source q).eval a = true ↔
    ∀ p ∈ q.1.zipIdx, full (flags q.2 p.2) = true → p.1.eval a = true := by
  simp only [source,CNF.eval_eq_true_iff,List.forall_mem_map,List.forall_mem_filter]

theorem pointwise (q : Input) (valid : ∀ c ∈ q.1, 0 < c.length ∧ c.length ≤ 3) (a : Assignment) :
    (∃ b : Assignment, b ∘ original = a ∧ AffineUnitPropagation.Holds (query q) b) ↔ (source q).eval a = true := by
  have legal p (hp : p ∈ q.1.zipIdx) : 0 < p.1.length ∧ p.1.length ≤ 3 := by
    obtain ⟨hi,eq⟩ := List.mem_zipIdx' hp
    apply valid
    rw [eq]
    exact List.getElem_mem hi
  constructor
  · rintro ⟨b,rfl,model⟩
    apply (source_exact q _).mpr
    intro p hp
    have fit := (query_exact q b).mp model p hp
    let e := enabled (b ∘ original) p.1 (flags q.2 p.2)
    let r := read b p.2
    exact (enabled_exact _ _ _ (legal p hp)).mp
      ((Research.clauseProjection e.1 e.2.1 e.2.2).mp ⟨r.1,r.2.1,r.2.2,fit⟩)
  · intro model
    let t (i : Nat) :=
      let e := enabled a (q.1.getD i []) (flags q.2 i)
      Research.select e.1 e.2.1 e.2.2
    let b := selectName a t
    have originalEq : b ∘ original = a := selectName_original a t
    refine ⟨b,originalEq,(query_exact q b).mpr ?_⟩
    intro p hp
    have readEq : read b p.2 = t p.2 := selectName_selectors a t p.2
    obtain ⟨idx,shape⟩ := List.mem_zipIdx' hp
    have lookup : q.1.getD p.2 [] = p.1 := (List.getD_eq_getElem _ _ idx).trans shape.symm
    have ok := (enabled_exact a p.1 (flags q.2 p.2) (legal p hp)).mpr ((source_exact q a).mp model p hp)
    rw [originalEq,readEq]
    simp only [t,lookup,localModel]
    exact Research.selectCorrect _ _ _ ok

theorem links_budget (q : Input) : 3 * (source q).length ≤ (query q).2.length := by
  let mark (i : Nat) := flags q.2 i
  have cap (p : Clause Nat × Nat) : full (mark p.2) = true → (localLinks p (mark p.2)).length = 3 := by
    intro ok
    change ((mark p.2).1 && (mark p.2).2.1 && (mark p.2).2.2) = true at ok
    obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    simp [localLinks,a,b,c]
  have counted (ps : List (Clause Nat × Nat)) :
      3 * (ps.filter fun p => full (mark p.2)).length ≤ (ps.flatMap fun p => localLinks p (mark p.2)).length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      by_cases ok : full (mark p.2) = true
      · simp only [List.filter_cons,ok,ite_true,List.length_cons,List.flatMap_cons,List.length_append,cap p ok]
        omega
      · simpa [List.filter_cons,ok,List.flatMap_cons] using ih.trans (Nat.le_add_left _ (localLinks p (mark p.2)).length)
  simpa only [query,source,List.length_map] using counted q.1.zipIdx

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.pointwise
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.links_budget
