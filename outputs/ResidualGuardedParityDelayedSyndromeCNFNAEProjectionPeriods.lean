import ResidualGuardedParityDelayedSyndromeCNFNAEProjection

/-! The projected conflict of independent neighbor pairs has only the common complement period. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

open Cofactor (Assignment)
open NAE (Hypergraph)

abbrev PairBits := Bool × Bool
abbrev PairWord (I : Type) := I → PairBits

def pairAdd (p d : PairBits) : PairBits := (p.1+d.1,p.2+d.2)

def translate {I : Type} (p d : PairWord I) : PairWord I := fun i => pairAdd (p i) (d i)

def Conflict {I : Type} (p : PairWord I) : Prop :=
  ∃ i j, p i = (false,false) ∧ p j = (true,true)

def Period {I : Type} (d : PairWord I) : Prop :=
  ∀ p, Conflict p ↔ Conflict (translate p d)

private theorem pairAdd_twice (p d : PairBits) : pairAdd (pairAdd p d) d = p := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,e⟩ := d
  cases a <;> cases b <;> cases c <;> cases e <;> decide

private theorem one_pairAdd_twice (p : PairBits) : pairAdd (true,true) (pairAdd (true,true) p) = p := by
  obtain ⟨a,b⟩ := p
  cases a <;> cases b <;> decide

theorem translate_twice {I : Type} (p d : PairWord I) : translate (translate p d) d = p :=
  funext fun i => pairAdd_twice (p i) (d i)

private theorem conflict_at_two {I : Type} {p : PairWord I} {i j : I}
    (only : ∀ k, k ≠ i → k ≠ j → (p k).1 ≠ (p k).2) (bad : Conflict p) :
    (p i = (false,false) ∧ p j = (true,true)) ∨
      (p i = (true,true) ∧ p j = (false,false)) := by
  obtain ⟨lo,hi,hlo,hhi⟩ := bad
  have seen (k : I) (same : (p k).1 = (p k).2) : k = i ∨ k = j := by
    classical
    by_contra! off
    exact only k off.1 off.2 same
  have l := seen lo (by rw [hlo])
  have h := seen hi (by rw [hhi])
  rcases l with rfl | rfl <;> rcases h with rfl | rfl
  · cases hlo.symm.trans hhi
  · exact .inl ⟨hlo,hhi⟩
  · exact .inr ⟨hhi,hlo⟩
  · cases hlo.symm.trans hhi

private theorem same_pair_delta {I : Type} {d : PairWord I} (period : Period d) {i j : I} (apart : i ≠ j) :
    ∃ b, d i = (b,b) ∧ d j = (b,b) := by
  classical
  let p : PairWord I := fun k => if k=i then (false,false) else if k=j then (true,true)
    else pairAdd (false,true) (d k)
  have low : p i = (false,false) := ite_eq_left rfl
  have high : p j = (true,true) := by simp only [p,ite_eq_right apart.symm,ite_true]
  have first : translate p d i = d i := by
    rw [translate,low]
    obtain ⟨a,b⟩ := d i
    cases a <;> cases b <;> decide
  have last : translate p d j = pairAdd (true,true) (d j) := by rw [translate,high]
  have others (k : I) (ki : k ≠ i) (kj : k ≠ j) :
      (translate p d k).1 ≠ (translate p d k).2 := by
    simp only [translate,p,ite_eq_right ki,ite_eq_right kj,pairAdd_twice]
    decide
  have crossed := conflict_at_two others ((period p).mp ⟨i,j,low,high⟩)
  rw [first,last] at crossed
  rcases crossed with ⟨di,dj⟩ | ⟨di,dj⟩
  · refine ⟨false,di,?_⟩
    rw [← one_pairAdd_twice (d j),dj]
    rfl
  · refine ⟨true,di,?_⟩
    rw [← one_pairAdd_twice (d j),dj]
    rfl

theorem common_period {I : Type} {d : PairWord I} (b : Bool) (all : ∀ i, d i = (b,b)) : Period d := by
  have send (p : PairWord I) (bad : Conflict p) : Conflict (translate p d) := by
    obtain ⟨i,j,lo,hi⟩ := bad
    cases b
    · exact ⟨i,j,by rw [translate,lo,all]; rfl,by rw [translate,hi,all]; rfl⟩
    · exact ⟨j,i,by rw [translate,hi,all]; rfl,by rw [translate,lo,all]; rfl⟩
  intro p
  exact ⟨send p,fun bad => translate_twice p d ▸ send (translate p d) bad⟩

theorem period_iff_common {I : Type} [Nontrivial I] (d : PairWord I) :
    Period d ↔ ∃ b : Bool, ∀ k, d k = (b,b) := by
  constructor
  · intro period
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨j,off⟩ := exists_ne i
    obtain ⟨b,anchor,_⟩ := same_pair_delta period off.symm
    refine ⟨b,fun k => ?_⟩
    by_cases same : k=i
    · exact same.symm ▸ anchor
    · obtain ⟨c,first,second⟩ := same_pair_delta period same
      have eq : c=b := congrArg Prod.fst (second.symm.trans anchor)
      exact first.trans (eq ▸ rfl)
  · rintro ⟨b,all⟩
    exact common_period b all

def complement {I : Type} (p : PairWord I) : PairWord I :=
  translate p (fun _ => (true,true))

theorem complement_twice {I : Type} (p : PairWord I) : complement (complement p) = p :=
  translate_twice p _

def normalize {I : Type} (anchor : I) (p : PairWord I) : PairWord I :=
  if (p anchor).1 then complement p else p

theorem normalize_conflict {I : Type} (anchor : I) (p : PairWord I) :
    Conflict (normalize anchor p) ↔ Conflict p := by
  unfold normalize
  split
  · exact ((common_period true (fun _ : I => rfl)) p).symm
  · exact Iff.rfl

private theorem complement_anchor {I : Type} (anchor : I) (p : PairWord I) :
    (complement p anchor).1 = (!(p anchor).1) := by
  change (p anchor).1 + true = (!(p anchor).1)
  cases (p anchor).1 <;> decide

theorem normalize_complement {I : Type} (anchor : I) (p : PairWord I) :
    normalize anchor (complement p) = normalize anchor p := by
  unfold normalize
  rw [complement_anchor,complement_twice]
  cases (p anchor).1 <;> rfl

theorem normalize_eq_iff {I : Type} (anchor : I) (p q : PairWord I) :
    normalize anchor p = normalize anchor q ↔ q = p ∨ q = complement p := by
  constructor
  · intro same
    cases hp : (p anchor).1 <;> cases hq : (q anchor).1
    · exact .inl (by simpa [normalize,hp,hq] using same.symm)
    · have eq : p = complement q := by simpa [normalize,hp,hq] using same
      exact .inr (by simpa only [complement_twice] using (congrArg complement eq).symm)
    · exact .inr (by simpa [normalize,hp,hq] using same.symm)
    · have eq : complement p = complement q := by simpa [normalize,hp,hq] using same
      exact .inl (by simpa only [complement_twice] using (congrArg complement eq).symm)
  · rintro (rfl | rfl)
    · rfl
    · exact (normalize_complement anchor p).symm

private theorem erase_triple (x y z : Nat) (hy : y ≠ x) (hz : z ≠ x) :
    ({x,y,z} : Finset Nat).erase x = {y,z} := by
  ext v
  simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨off,same | right⟩
    · exact (off same).elim
    · exact right
  · rintro (rfl | rfl)
    · exact ⟨hy,Or.inr (Or.inl rfl)⟩
    · exact ⟨hz,Or.inr (Or.inr rfl)⟩

theorem projects_singleton_pairWord {I : Type} (edges : Hypergraph) (x : Nat) (a : Assignment)
    (first second : I → Nat) (off : ∀ i, first i ≠ x ∧ second i ≠ x)
    (covers : ∀ e : Finset Nat, e ∈ edges ∧ x ∈ e ↔ ∃ i, e = {x,first i,second i}) :
    Projects edges {x} a ↔ ¬ Conflict (fun i => (a (first i),a (second i))) := by
  have force (b : Bool) : Forced edges x a b ↔ ∃ i, (a (first i),a (second i)) = (b,b) := by
    constructor
    · rintro ⟨e,he,hx,fixed⟩
      obtain ⟨i,rfl⟩ := (covers e).mp ⟨he,hx⟩
      rw [erase_triple _ _ _ (off i).1 (off i).2] at fixed
      exact ⟨i,Prod.ext (fixed _ (Finset.mem_insert_self ..)) (fixed _ (by simp))⟩
    · rintro ⟨i,eq⟩
      let e : Finset Nat := {x,first i,second i}
      obtain ⟨he,hx⟩ := (covers e).mpr ⟨i,rfl⟩
      refine ⟨e,he,hx,?_⟩
      rw [show e.erase x = {first i,second i} from erase_triple _ _ _ (off i).1 (off i).2]
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | last
      · exact congrArg Prod.fst eq
      · obtain rfl := Finset.mem_singleton.mp last
        exact congrArg Prod.snd eq
  rw [projects_singleton_iff,force,force]
  simp only [Conflict]
  constructor
  · rintro no ⟨i,j,hl,hr⟩
    exact no ⟨⟨i,hl⟩,j,hr⟩
  · rintro no ⟨⟨i,hl⟩,j,hr⟩
    exact no ⟨i,j,hl,hr⟩

abbrev IncidentIndex (edges : Hypergraph) (x : Nat) :=
  ↥(edges.filter fun e => x ∈ e)

def readPairs {I : Type} (first second : I → Nat) (a : Assignment) : PairWord I :=
  fun i => (a (first i),a (second i))

private theorem realizes_all_words {I : Type} (first second : I → Nat)
    (distinct : Function.Injective (fun p : I × Bool => if p.2 then second p.1 else first p.1)) (w : PairWord I) :
    ∃ a : Assignment, readPairs first second a = w := by
  classical
  let name (p : I × Bool) : Nat := if p.2 then second p.1 else first p.1
  let bit (p : I × Bool) : Bool := if p.2 then (w p.1).2 else (w p.1).1
  let a : Assignment := fun v => if h : ∃ p, name p = v then bit h.choose else false
  have read (p : I × Bool) : a (name p) = bit p := by
    have hit : ∃ q, name q = name p := ⟨p,rfl⟩
    have same : hit.choose = p := distinct hit.choose_spec
    rw [show a (name p) = bit hit.choose from dite_eq_left hit,same]
  exact ⟨a,funext fun i => Prod.ext (read (i,false)) (read (i,true))⟩

theorem independent_pair_chart {edges : Hypergraph} (uniform : NAE.ThreeUniform edges)
    (expand : NAE.LargeUnions edges 2) (x : Nat) :
    ∃ first second : IncidentIndex edges x → Nat,
      (∀ a, Projects edges {x} a ↔ ¬ Conflict (readPairs first second a)) ∧
        ∀ w : PairWord (IncidentIndex edges x), ∃ a, readPairs first second a = w := by
  let I := IncidentIndex edges x
  have actual (i : I) : i.val ∈ edges ∧ x ∈ i.val := Finset.mem_filter.mp i.property
  have pairs (i : I) : ∃ y z : Nat, y ≠ z ∧ i.val.erase x = {y,z} := by
    apply Finset.card_eq_two.mp
    rw [Finset.card_erase_of_mem (actual i).2,uniform _ (actual i).1]
  choose first second apart erased using pairs
  have firstIn (i : I) : first i ∈ i.val.erase x := by rw [erased i]; simp
  have secondIn (i : I) : second i ∈ i.val.erase x := by rw [erased i]; simp
  have tri (i : I) : i.val = {x,first i,second i} := by
    calc
      i.val = Insert.insert x (i.val.erase x) := (Finset.insert_erase (actual i).2).symm
      _ = _ := by rw [erased i]
  have covers (e : Finset Nat) : e ∈ edges ∧ x ∈ e ↔ ∃ i, e = {x,first i,second i} := by
    constructor
    · intro live
      let i : I := ⟨e,Finset.mem_filter.mpr live⟩
      exact ⟨i,tri i⟩
    · rintro ⟨i,eq⟩
      rw [← tri i] at eq
      rw [eq]
      exact actual i
  refine ⟨first,second,fun a => projects_singleton_pairWord edges x a _ _
    (fun i => ⟨(Finset.mem_erase.mp (firstIn i)).1,(Finset.mem_erase.mp (secondIn i)).1⟩) covers,?_⟩
  intro w
  refine realizes_all_words first second ?_ w
  let coord (p : I × Bool) := if p.2 then second p.1 else first p.1
  change Function.Injective coord
  have coordIn (p : I × Bool) : coord p ∈ p.1.val.erase x := by
    obtain ⟨i,b⟩ := p
    cases b
    · exact firstIn i
    · exact secondIn i
  rintro ⟨i,b⟩ ⟨j,c⟩ same
  have edge : i.val = j.val := by
    by_contra different
    have small := NAE.overlap_small uniform expand (actual i).1 (actual j).1 different
    obtain ⟨off,inside⟩ := Finset.mem_erase.mp (coordIn (i,b))
    have crossed : coord (i,b) ∈ i.val ∩ j.val :=
      Finset.mem_inter.mpr ⟨inside,same.symm ▸ (Finset.mem_erase.mp (coordIn (j,c))).2⟩
    have singleton : ({x} : Finset Nat) = i.val ∩ j.val :=
      Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
        (Finset.mem_inter.mpr ⟨(actual i).2,(actual j).2⟩)) (by simpa using small)
    rw [← singleton] at crossed
    exact off (Finset.mem_singleton.mp crossed)
  have equal : i = j := Subtype.ext edge
  subst j
  cases b <;> cases c
  · rfl
  · exact (apart i same).elim
  · exact (apart i same.symm).elim
  · rfl

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.period_iff_common
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.projects_singleton_pairWord
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.independent_pair_chart
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.CNFBlock.Frontier.NAEProjection.normalize_eq_iff
