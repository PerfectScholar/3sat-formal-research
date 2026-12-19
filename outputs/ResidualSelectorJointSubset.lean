import ResidualSelectorJointSpan
import ResidualSelectorJointNative

namespace CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Cofactor (Assignment)
open AffineRows (Equations)

def selectedFlags (chosen : CNF Nat) (p : Clause Nat × Nat) : Bits :=
  (chosen.contains (link p 0),chosen.contains (link p 1),chosen.contains (link p 2))

def fromLinks (p : CNF Nat × CNF Nat) : Input := (p.1,p.1.zipIdx.map (selectedFlags p.2))

private theorem lookup {f chosen : CNF Nat} {c : Clause Nat × Nat} (hc : c ∈ f.zipIdx) :
    flags (fromLinks (f,chosen)).2 c.2 = selectedFlags chosen c := by
  obtain ⟨hi,shape⟩ := List.mem_zipIdx' hc
  have bound : c.2 < (f.zipIdx.map (selectedFlags chosen)).length := by simpa using hi
  simp only [flags,fromLinks,List.getD_eq_getElem _ _ bound,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,← shape]

private theorem selected_mem (chosen : CNF Nat) (p : Clause Nat × Nat) (l : Clause Nat) :
    l ∈ localLinks p (selectedFlags chosen p) ↔ l ∈ links p ∧ l ∈ chosen := by
  have test (k : Nat) : l ∈ (if chosen.contains (link p k) then [link p k] else []) ↔ l = link p k ∧ link p k ∈ chosen := by
    simp only [List.contains_iff_mem]
    by_cases yes : link p k ∈ chosen <;> simp [yes]
  change l ∈ ((if chosen.contains (link p 0) then [link p 0] else []) ++
      (if chosen.contains (link p 1) then [link p 1] else []) ++
      (if chosen.contains (link p 2) then [link p 2] else [])) ↔ _
  rw [List.mem_append,List.mem_append,test 0,test 1,test 2]
  simp only [links,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ((⟨rfl,h⟩ | ⟨rfl,h⟩) | ⟨rfl,h⟩)
    · exact ⟨Or.inl rfl,h⟩
    · exact ⟨Or.inr (Or.inl rfl),h⟩
    · exact ⟨Or.inr (Or.inr rfl),h⟩
  · rintro ⟨(rfl | rfl | rfl),yes⟩
    · exact Or.inl (Or.inl ⟨rfl,yes⟩)
    · exact Or.inl (Or.inr ⟨rfl,yes⟩)
    · exact Or.inr ⟨rfl,yes⟩

theorem selected_links_exact {f chosen : CNF Nat} (subset : chosen ⊆ (encode f).2) (b : Assignment) :
    AffineUnitPropagation.Holds (query (fromLinks (f,chosen))) b ↔ (encode f).1.Holds b ∧ chosen.eval b = true := by
  have member (c : Clause Nat) : c ∈ (query (fromLinks (f,chosen))).2 ↔ c ∈ chosen := by
    change c ∈ (f.zipIdx.flatMap fun p => localLinks p (flags (fromLinks (f,chosen)).2 p.2)) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨p,hp,inGroup⟩
      rw [lookup hp] at inGroup
      exact ((selected_mem _ _ _).mp inGroup).2
    · intro h
      obtain ⟨p,hp,inGroup⟩ := List.mem_flatMap.mp (subset h)
      exact ⟨p,hp,by rw [lookup hp]; exact (selected_mem _ _ _).mpr ⟨inGroup,h⟩⟩
  simp only [AffineUnitPropagation.Holds,CNF.eval_eq_true_iff,member]
  rfl

theorem selected_pointwise {f chosen : CNF Nat} (subset : chosen ⊆ (encode f).2)
    (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) (a : Assignment) :
    (∃ b : Assignment, b ∘ original = a ∧ (encode f).1.Holds b ∧ chosen.eval b = true) ↔
      (source (fromLinks (f,chosen))).eval a = true := by
  simpa only [selected_links_exact subset] using pointwise (fromLinks (f,chosen)) valid a

theorem original_consequences {f chosen : CNF Nat} (subset : chosen ⊆ (encode f).2)
    (valid : ∀ c ∈ f, 0 < c.length ∧ c.length ≤ 3) (P : Assignment → Prop) :
    (∀ b : Assignment, (encode f).1.Holds b → chosen.eval b = true → P (b ∘ original)) ↔
      ∀ a : Assignment, (source (fromLinks (f,chosen))).eval a = true → P a := by
  constructor
  · intro h a aModel
    obtain ⟨b,rfl,board,passed⟩ := (selected_pointwise subset valid a).mpr aModel
    exact h b board passed
  · intro h b board passed
    exact h _ ((selected_pointwise subset valid _).mp ⟨b,rfl,board,passed⟩)

private theorem separate (p : Clause Nat × Nat) (i j : Nat) (different : i ≠ j) : link p i ≠ link p j := by
  intro eq
  have keys : selector p.2 i = selector p.2 j := congrArg (fun c : Clause Nat => (c.headD (0,false)).1) eq
  unfold selector at keys
  omega

private theorem links_nodup (p : Clause Nat × Nat) : (links p).Nodup := by
  simp [links,separate p 0 1 (by decide),separate p 0 2 (by decide),separate p 1 2 (by decide)]

private theorem selected_nodup (f chosen : CNF Nat) : (query (fromLinks (f,chosen))).2.Nodup := by
  let group (p : Clause Nat × Nat) := localLinks p (flags (fromLinks (f,chosen)).2 p.2)
  change (f.zipIdx.flatMap group).Nodup
  rw [List.nodup_flatMap]
  constructor
  · intro p _
    have allMasks (mark : Bits) : (localLinks p mark).Nodup := by
      rcases mark with ⟨x,y,z⟩
      cases x <;> cases y <;> cases z <;>
        simp [localLinks,separate p 0 1 (by decide),separate p 0 2 (by decide),separate p 1 2 (by decide)]
    exact allMasks _
  · have slots : f.zipIdx.Pairwise (fun p r => p.2 ≠ r.2) := by
      have indices : (f.zipIdx.map Prod.snd).Nodup := by
        rw [List.zipIdx_map_snd]
        exact List.nodup_range' _
      simpa only [List.Nodup,List.pairwise_map] using indices
    apply slots.imp
    intro p r neq
    rw [Function.onFun,List.disjoint_left]
    intro c hp hr
    have key (q : Clause Nat × Nat) (hc : c ∈ group q) :
        4*q.2+1 ≤ (c.headD (0,false)).1 ∧ (c.headD (0,false)).1 ≤ 4*q.2+3 := by
      have inside : c ∈ links q := by
        let mark := flags (fromLinks (f,chosen)).2 q.2
        change c ∈ localLinks q mark at hc
        rcases mark with ⟨x,y,z⟩
        cases x <;> cases y <;> cases z <;>
          simp_all [localLinks,links,List.mem_cons,List.not_mem_nil,or_false] <;> tauto
      simp only [links,List.mem_cons,List.not_mem_nil,or_false] at inside
      rcases inside with rfl | rfl | rfl <;> simp [link,selector]
    have left := key p hp
    have right := key r hr
    omega

theorem selected_budget {f chosen : CNF Nat} : 3 * (source (fromLinks (f,chosen))).length ≤ chosen.length := by
  apply (links_budget (fromLinks (f,chosen))).trans
  apply (selected_nodup f chosen).length_le_of_subset
  intro c hc
  obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp hc
  rw [lookup (f := f) (chosen := chosen) hp] at inside
  exact ((selected_mem _ _ _).mp inside).2

private theorem selected_all {f chosen : CNF Nat} {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx)
    (hit : full (flags (fromLinks (f,chosen)).2 p.2) = true) : links p ⊆ chosen := by
  rw [lookup hp] at hit
  change (chosen.contains (link p 0) && chosen.contains (link p 1) && chosen.contains (link p 2)) = true at hit
  obtain ⟨both,c⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
  intro d hd
  simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact List.contains_iff_mem.mp a
  · exact List.contains_iff_mem.mp b
  · exact List.contains_iff_mem.mp c

theorem selected_spare_no_new_affine {f chosen : CNF Nat} (subset : chosen ⊆ (encode f).2)
    (spare : ∀ p ∈ f.zipIdx, ¬ links p ⊆ chosen) (G : Equations) :
    (∀ a : Assignment, (encode f).1.Holds a → chosen.eval a = true → G.Holds a) ↔
      ∀ a : Assignment, (encode f).1.Holds a → G.Holds a := by
  have available : HasSpare (fromLinks (f,chosen)) := by
    intro p hp
    exact Bool.eq_false_of_not_eq_true (fun hit => spare p hp (selected_all hp hit))
  have law := spare_no_new_affine (fromLinks (f,chosen)) available G
  change (∀ a : Assignment, AffineUnitPropagation.Holds (query (fromLinks (f,chosen))) a → G.Holds a) ↔
    ∀ a : Assignment, (encode f).1.Holds a → G.Holds a at law
  simpa only [selected_links_exact subset,and_imp] using law

theorem selected_pair_no_new_affine {f chosen : CNF Nat} (subset : chosen ⊆ (encode f).2)
    (few : chosen.length < 3) (G : Equations) :
    (∀ a : Assignment, (encode f).1.Holds a → chosen.eval a = true → G.Holds a) ↔
      ∀ a : Assignment, (encode f).1.Holds a → G.Holds a := by
  apply selected_spare_no_new_affine subset _ G
  intro p _ all
  have size : 3 ≤ chosen.length := (links_nodup p).length_le_of_subset all
  omega

def Learn (f : CNF Nat) (before after : Equations) : Prop :=
  ∃ chosen : CNF Nat, ∃ newRows : Equations,
    chosen ⊆ (encode f).2 ∧ (∀ p ∈ f.zipIdx, ¬ links p ⊆ chosen) ∧
    (∀ a : Assignment, before.Holds a → chosen.eval a = true → newRows.Holds a) ∧ after = newRows ++ before

theorem incomplete_learning_noop {f : CNF Nat} {after : Equations}
    (trace : Relation.ReflTransGen (Learn f) (encode f).1 after) : AffineWidthTwo.Equivalent after (encode f).1 := by
  induction trace with
  | refl => exact fun _ => Iff.rfl
  | tail _ take ih =>
    obtain ⟨chosen,newRows,sub,spare,sound,rfl⟩ := take
    have prior := (selected_spare_no_new_affine sub spare newRows).mp (fun a board => sound a ((ih a).mpr board))
    intro a
    simp only [AffineSystem.Holds,List.forall_mem_append]
    exact ⟨fun h => (ih a).mp h.2,fun h => ⟨prior a h,(ih a).mpr h⟩⟩

theorem fromLinks_poly : ComputableInPolyTime fromLinks (encPair encCNF encCNF) encInput := by
  let encRow := BatchBinary.encRow
  let encEntry := encPair encRow encUnary
  let encSelected := encPair encCNF encCNF
  let src := fst encCNF encCNF
  let p := fst encSelected encEntry
  let item := snd encSelected encEntry
  let test (k : Nat) := contains p.snd' ((link_poly k).comp item)
  have mark : ComputableInPolyTime (fun v : (CNF Nat × CNF Nat) × (Clause Nat × Nat) => selectedFlags v.1.2 v.2)
      (encPair encSelected encEntry) encBitsTriple := (test 0).prod ((test 1).prod (test 2))
  exact src.prod (mapWithInput (f := fun (p : CNF Nat × CNF Nat) c => selectedFlags p.2 c)
    ((zipIdx encRow).comp src) mark)

end CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint

#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.selected_pointwise
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.original_consequences
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.selected_budget
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.selected_pair_no_new_affine
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.incomplete_learning_noop
#print axioms CanonicalResidual.PhaseJoin.AffinePropagationBarrier.Joint.fromLinks_poly
