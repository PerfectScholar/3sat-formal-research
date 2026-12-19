import ResidualBinaryFrameSharedProjectionNative
import ResidualAffineScopedImageQuiet

/-! Project the selector reduction onto its selected occurrences. -/
namespace CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts

open Cslib.Logic.PL Cslib.Complexity
open AffineAbsorption (State affineImplies_exact)
open PhaseJoin.AffinePropagationBarrier (row selector original pickLiteral link links link_eval widths_and_live)
open GuardedCoreProjection (Agree)

abbrev Port := Nat × Literal Nat
abbrev selectorState := PhaseJoin.AffinePropagationBarrier.encode

def port (p : Clause Nat × Nat) (k : Nat) : Port := (selector p.2 k,pickLiteral p.1 k)

def ports (f : CNF Nat) : List Port := f.zipIdx.flatMap fun p => [port p 0,port p 1,port p 2]

theorem ports_mem {f : CNF Nat} {d : Port} :
    d ∈ ports f ↔ ∃ p ∈ f.zipIdx, ∃ k ≤ 2, d = port p k := by
  simp only [ports,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨p,hp,rfl | rfl | rfl⟩
    · exact ⟨p,hp,0,by decide,rfl⟩
    · exact ⟨p,hp,1,by decide,rfl⟩
    · exact ⟨p,hp,2,by decide,rfl⟩
  · rintro ⟨p,hp,k,cap,rfl⟩
    have which : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases which with rfl | rfl | rfl <;> exact ⟨p,hp,by simp⟩

theorem ports_functional {f : CNF Nat} {d e : Port} (hd : d ∈ ports f) (he : e ∈ ports f)
    (same : d.1 = e.1) : d = e := by
  obtain ⟨⟨r,i⟩,hr,k,kBound,rfl⟩ := ports_mem.mp hd
  obtain ⟨⟨s,j⟩,hs,l,lBound,rfl⟩ := ports_mem.mp he
  change selector i k = selector j l at same
  unfold selector at same
  have indices : i = j ∧ k = l := by omega
  obtain ⟨rfl,rfl⟩ := indices
  obtain ⟨_,rEq⟩ := List.mem_zipIdx' hr
  obtain ⟨_,sEq⟩ := List.mem_zipIdx' hs
  have eq : r = s := rEq.trans sEq.symm
  subst s
  rfl

def Edge (f : CNF Nat) (x y : Nat) : Prop :=
  ∃ p ∈ ports f, ∃ q ∈ ports f, p.1 = x ∧ q.1 = y ∧ p.2.1 = q.2.1 ∧ p.2.2 ≠ q.2.2

theorem edge_symm {f : CNF Nat} {x y : Nat} (edge : Edge f x y) : Edge f y x := by
  obtain ⟨p,hp,q,hq,px,qy,names,signs⟩ := edge
  exact ⟨q,hq,p,hp,qy,px,names.symm,Ne.symm signs⟩

theorem edge_irrefl (f : CNF Nat) (x : Nat) : ¬ Edge f x x := by
  rintro ⟨p,hp,q,hq,px,qx,_,signs⟩
  obtain rfl := ports_functional hp hq (px.trans qx.symm)
  exact signs rfl

def Compatible (f : CNF Nat) (a : Assignment) : Prop :=
  ∀ x y, Edge f x y → ¬ (a x = true ∧ a y = true)

private theorem row_has_selector (i k : Nat) (cap : k ≤ 2) : selector i k ∈ (row i).vars := by
  have which : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases which with rfl | rfl | rfl <;> simp [row]

private theorem board_reads {f : CNF Nat} {d : Port} (hd : d ∈ ports f) : d.1 ∈ XORSAT.labels (selectorState f).1 := by
  obtain ⟨p,hp,k,cap,rfl⟩ := ports_mem.mp hd
  exact XORSAT.mem_labels.mpr ⟨row p.2,List.mem_map_of_mem hp,row_has_selector p.2 k cap⟩

private theorem link_used {f : CNF Nat} {p : Clause Nat × Nat} (hp : p ∈ f.zipIdx) {k : Nat} (cap : k ≤ 2) :
    link p k ∈ (selectorState f).2 := by
  apply List.mem_flatMap.mpr
  have which : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  refine ⟨p,hp,?_⟩
  rcases which with rfl | rfl | rfl <;> simp [links]

private theorem frame_reads {f : CNF Nat} {d : Port} (hd : d ∈ ports f) : d.1 ∈ (selectorState f).2.vars := by
  obtain ⟨p,hp,k,cap,rfl⟩ := ports_mem.mp hd
  exact CNF.mem_vars.mpr ⟨link p k,link_used hp cap,false,List.mem_cons_self⟩

private theorem board_not_original {f : CNF Nat} {v : Nat} (hv : v ∈ XORSAT.labels (selectorState f).1) : v % 4 ≠ 0 := by
  obtain ⟨e,used,read⟩ := XORSAT.mem_labels.mp hv
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  simp only [row,List.mem_cons,List.not_mem_nil,or_false] at read
  rcases read with rfl | rfl | rfl <;> unfold selector <;> omega

theorem frame_width (f : CNF Nat) : ∀ c ∈ (selectorState f).2, c.length ≤ 2 :=
  fun c hc => ((widths_and_live f).2 c hc).1.le

theorem frame_iff (f : CNF Nat) (a : Assignment) : (selectorState f).2.eval a = true ↔
    ∀ d ∈ ports f, a d.1 = true → a (original d.2.1) = d.2.2 := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro all d hd selected
    obtain ⟨p,hp,k,cap,rfl⟩ := ports_mem.mp hd
    have hit := (link_eval a p k).mp (all _ (link_used hp cap)) selected
    simpa only [port,Literal.eval,beq_iff_eq,Function.comp_apply] using hit
  · intro all c hc
    obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp hc
    simp only [links,List.mem_cons,List.not_mem_nil,or_false] at hr
    have meets (k : Nat) (cap : k ≤ 2) : (link p k).eval a = true := by
      apply (link_eval a p k).mpr
      intro sel
      have hit := all (port p k) (ports_mem.mpr ⟨p,hp,k,cap,rfl⟩) sel
      simpa only [port,Literal.eval,beq_iff_eq,Function.comp_apply] using hit
    rcases hr with rfl | rfl | rfl
    · exact meets 0 (by decide)
    · exact meets 1 (by decide)
    · exact meets 2 (by decide)

private def originalValue (f : CNF Nat) (a : Assignment) (x : Nat) : Bool :=
  (ports f).any fun p => p.2.1 == x && p.2.2 && a p.1

private def complete (f : CNF Nat) (a : Assignment) (v : Nat) : Bool :=
  if v % 4 = 0 then originalValue f a (v/4-1) else a v

private theorem complete_original (f : CNF Nat) (a : Assignment) (v : Nat) :
    complete f a (original v) = originalValue f a v := by
  have residue : original v % 4 = 0 := by unfold original; omega
  have index : original v / 4 - 1 = v := by unfold original; omega
  simp only [complete,residue,ite_true,index]

private theorem complete_agrees {f : CNF Nat} (a : Assignment) :
    Agree (XORSAT.labels (selectorState f).1) (complete f a) a :=
  fun _ h => ite_eq_right (board_not_original h)

theorem project_compatible (f : CNF Nat) (a : Assignment) :
    (project (selectorState f)).eval a = true ↔ Compatible f a := by
  rw [project_exact (frame_width f)]
  constructor
  · rintro ⟨b,model,agrees⟩ x y edge ⟨xs,ys⟩
    obtain ⟨p,hp,q,hq,rfl,rfl,same,opposite⟩ := edge
    have left := (frame_iff f b).mp model p hp ((agrees p.1 (board_reads hp)).trans xs)
    have right := (frame_iff f b).mp model q hq ((agrees q.1 (board_reads hq)).trans ys)
    rw [same] at left
    exact opposite (left.symm.trans right)
  · intro fits
    refine ⟨complete f a,(frame_iff f _).mpr ?_,complete_agrees a⟩
    intro p hp active
    have selected := (complete_agrees a p.1 (board_reads hp)).symm.trans active
    rw [complete_original]
    cases sign : p.2.2
    · apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨q,hq,here⟩ := List.any_eq_true.mp hit
      simp only [Bool.and_eq_true,beq_iff_eq] at here
      have edge : Edge f p.1 q.1 := ⟨p,hp,q,hq,rfl,rfl,here.1.1.symm,by simp [sign,here.1.2]⟩
      exact fits _ _ edge ⟨selected,here.2⟩
    · exact List.any_eq_true.mpr ⟨p,hp,by simp [sign,selected]⟩

private theorem one_active (f : CNF Nat) (x : Nat) (value : Bool) :
    Compatible f (fun v => decide (v = x) && value) := by
  rintro u v edge ⟨hu,hv⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hu hv
  obtain ⟨rfl,_⟩ := hu
  obtain ⟨rfl,_⟩ := hv
  exact edge_irrefl f _ edge

private theorem negative_pair_eval (a : Assignment) (x y : Nat) :
    Clause.eval a [(x,false),(y,false)] = true ↔ ¬ (a x = true ∧ a y = true) := by
  cases hx : a x <;> cases hy : a y <;> simp [Clause.eval_cons,Literal.eval,hx,hy]

private theorem pair_shape {f : CNF Nat} {x y : Nat} {b c : Bool} (apart : x ≠ y)
    (entailed : ∀ a, Compatible f a → Clause.eval a [(x,b),(y,c)] = true) :
    b = false ∧ c = false ∧ Edge f x y := by
  by_contra missing
  let pick (v : Nat) := if v = x then !b else if v = y then !c else false
  have good : Compatible f pick := by
    have chosen (v : Nat) (bit : pick v = true) : (v = x ∧ b = false) ∨ (v = y ∧ c = false) := by
      by_cases one : v = x
      · exact Or.inl ⟨one,by simpa [pick,one] using bit⟩
      · by_cases two : v = y
        · have read : pick v = !c := by simp only [pick,ite_eq_right one,ite_eq_left two]
          exact Or.inr ⟨two,by simpa [read] using bit⟩
        · simp [pick,one,two] at bit
    rintro u v edge ⟨onU,onV⟩
    rcases chosen u onU with ⟨rfl,hb⟩ | ⟨rfl,hc⟩ <;> rcases chosen v onV with ⟨rfl,xb⟩ | ⟨rfl,xc⟩
    · exact edge_irrefl f _ edge
    · exact missing ⟨hb,xc,edge⟩
    · exact missing ⟨xb,hc,edge_symm edge⟩
    · exact edge_irrefl f _ edge
  have first : pick x = !b := by simp [pick]
  have second : pick y = !c := by simp [pick,apart.symm]
  have wrong := entailed pick good
  cases b <;> cases c <;> simp [Clause.eval_cons,Literal.eval,first,second] at wrong

theorem trim_row_iff (f : CNF Nat) (r : Clause Nat) : r ∈ (trim (selectorState f)).2 ↔
    ∃ x y, Edge f x y ∧ r = [(x,false),(y,false)] := by
  constructor
  · intro retained
    have kept := List.mem_filter.mp retained
    have short := (project_row kept.1).1
    have follows : ∀ a, Compatible f a → r.eval a = true := fun a good =>
      (CNF.eval_eq_true_iff ..).mp ((project_compatible f a).mpr good) r kept.1
    rcases r with _ | ⟨⟨x,b⟩,_ | ⟨⟨y,c⟩,tail⟩⟩
    · have wrong := follows _ (one_active f 0 false)
      simp at wrong
    · have wrong := follows _ (one_active f x (!b))
      cases b <;> simp [Clause.eval_cons,Literal.eval] at wrong
    · have none : tail = [] := by simpa using short
      subst tail
      by_cases apart : x ≠ y
      · obtain ⟨rfl,rfl,edge⟩ := pair_shape apart follows
        exact ⟨x,y,edge,rfl⟩
      · have same := Classical.not_not.mp apart
        subst y
        by_cases sign : b = c
        · subst c
          have wrong := follows _ (one_active f x (!b))
          cases b <;> simp [Clause.eval_cons,Literal.eval] at wrong
        · have always : ConsequenceClosure.affineImplies (selectorState f).1 [(x,b),(x,c)] = true :=
            (affineImplies_exact ..).mpr fun a _ => by
              cases b <;> cases c <;> cases ha : a x <;> simp_all [Clause.eval_cons,Literal.eval]
          have keep := kept.2
          change (!ConsequenceClosure.affineImplies (selectorState f).1 [(x,b),(x,c)]) = true at keep
          simp [always] at keep
  · rintro ⟨x,y,edge,rfl⟩
    obtain ⟨p,hp,q,hq,rfl,rfl,source,signs⟩ := edge
    have edge : Edge f p.1 q.1 := ⟨p,hp,q,hq,rfl,rfl,source,signs⟩
    have left := (mem_interface (selectorState f) p.1).mpr ⟨frame_reads hp,board_reads hp⟩
    have right := (mem_interface (selectorState f) q.1).mpr ⟨frame_reads hq,board_reads hq⟩
    let c : Clause Nat := [(p.1,false),(q.1,false)]
    have short : c.length ≤ 2 := le_rfl
    have listed : c ∈ BinaryCoreSummary.catalog (interface (selectorState f)) :=
      (BinaryCoreSummary.catalog_spec _ _).mpr ⟨short,by simp [c,left,right]⟩
    have valid : c ∈ project (selectorState f) := List.mem_filter.mpr ⟨listed,
      (clauseCheck_exact (frame_width f) c short).mpr (fun a sat => (negative_pair_eval ..).mpr
        ((project_compatible f a).mp ((project_exact (frame_width f) a).mpr
          ⟨a,sat,fun _ _ => rfl⟩) _ _ edge))⟩
    have keep : ConsequenceClosure.affineImplies (selectorState f).1 c = false := by
      apply Bool.eq_false_iff.mpr
      intro implied
      have apart : p.1 ≠ q.1 := fun eq => edge_irrefl f p.1 (eq ▸ edge)
      obtain ⟨a,board,onP,onQ⟩ := AffineScopedImage.selector_board_full_pairs f apart true true
      have good := (affineImplies_exact ..).mp implied a board
      exact (negative_pair_eval ..).mp good ⟨onP,onQ⟩
    change c ∈ (trim (selectorState f)).2
    refine List.mem_filter.mpr ⟨valid,?_⟩
    change (!ConsequenceClosure.affineImplies (selectorState f).1 c) = true
    rw [keep]
    rfl

end CanonicalResidual.BinaryFrameMonomials.SharedProjection.SelectorConflicts
