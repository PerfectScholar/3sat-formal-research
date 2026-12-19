import ResidualAffineBinaryCoverOptimal
import ResidualPairProjectionSupportSynthesis
import BinaryCoreBarrier

namespace CanonicalResidual.AffineBinaryCover

open Cslib.Logic.PL
open Cslib.BitString (bitEquiv)
open ParityMajorityCover (BitField Vector Word)
open BoundaryStates (MajorityClosed Fits PairTests)
open PairProjectionSupport (lists mem_lists)
open Module

set_option maxHeartbeats 3100000
set_option maxRecDepth 14000

variable {ι : Type} [Fintype ι]

def readBits (a : Word ι) : Vector ι := fun i => bitEquiv.symm (a i)

def writeBits (a : Vector ι) : Word ι := fun i => bitEquiv (a i)

omit [Fintype ι] in
@[simp] theorem read_write (a : Vector ι) : readBits (writeBits a) = a := by
  funext i
  exact bitEquiv.symm_apply_apply (a i)

omit [Fintype ι] in
@[simp] theorem write_read (a : Word ι) : writeBits (readBits a) = a := by
  funext i
  exact bitEquiv.apply_symm_apply (a i)

omit [Fintype ι] in
private theorem read_majority (a b c : Word ι) :
    readBits (fun i => BoundaryStates.majority (a i) (b i) (c i)) =
      majority (readBits a) (readBits b) (readBits c) := by
  funext i
  have eq (x y z : Bool) :
      bitEquiv.symm (BoundaryStates.majority x y z) =
        bitEquiv.symm x * bitEquiv.symm y + bitEquiv.symm x * bitEquiv.symm z +
          bitEquiv.symm y * bitEquiv.symm z := by cases x <;> cases y <;> cases z <;> decide
  exact eq (a i) (b i) (c i)

omit [Fintype ι] in
theorem stable_iff_majority (P : Vector ι → Prop) :
    Stable P ↔ MajorityClosed (fun a : Word ι => P (readBits a)) := by
  constructor
  · intro stable a b c ha hb hc
    change P (readBits (fun i => BoundaryStates.majority (a i) (b i) (c i)))
    rw [read_majority]
    exact stable _ _ _ ha hb hc
  · intro stable a b c ha hb hc
    have h := stable (writeBits a) (writeBits b) (writeBits c)
      (by simpa using ha) (by simpa using hb) (by simpa using hc)
    simpa only [read_majority, read_write] using h

noncomputable def hull (P : Word ι → Prop) : CNF ι := by
  classical
  exact (lists 2 (Finset.univ : Finset (Literal ι)).toList).filter
    fun r => decide (∀ a, P a → r.eval a = true)

theorem mem_hull {P : Word ι → Prop} {r : Clause ι} :
    r ∈ hull P ↔ r.length ≤ 2 ∧ ∀ a, P a → r.eval a = true := by
  classical
  simp [hull,mem_lists,List.subset_def]

omit [Fintype ι] in
private theorem negated_fails (q : Clause ι) (a : Word ι) :
    Clause.eval a (q.map Std.Sat.Literal.negate) = false ↔ Fits a q := by
  simp only [Clause.eval_eq_false_iff,Fits,List.forall_mem_map]
  refine forall_congr' fun l => forall_congr' fun _ => ?_
  change a l.1 = !(!l.2) ↔ a l.1 = l.2
  rw [Bool.not_not]

theorem hull_exact {P : Word ι → Prop} (closed : MajorityClosed P) (a : Word ι) :
    (hull P).eval a = true ↔ P a := by
  classical
  constructor
  · intro model
    let pins := (Finset.univ : Finset ι).toList.map fun i => (i,a i)
    have entry {l : Literal ι} (used : l ∈ pins) : a l.1 = l.2 := by
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp used
      rfl
    have tests : PairTests P pins := by
      intro q small subset
      by_contra absent
      let bad : Clause ι := q.map Std.Sat.Literal.negate
      have valid : ∀ m, P m → bad.eval m = true := by
        intro m hm
        cases hit : bad.eval m
        · exact (absent ⟨m,hm,(negated_fails q m).mp hit⟩).elim
        · rfl
      have stored : bad ∈ hull P := mem_hull.mpr ⟨by simpa [bad] using small,valid⟩
      have falseRow := (negated_fails q a).mpr fun l hl => entry (subset l hl)
      exact Bool.false_ne_true (falseRow.symm.trans ((CNF.eval_eq_true_iff ..).mp model bad stored))
    obtain ⟨m,hm,matchPins⟩ := BoundaryStates.extendFromPairTests P closed pins tests
    have same : m = a := funext fun i =>
      matchPins (i,a i) (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ _)))
    rwa [same] at hm
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (mem_hull.mp hr).2 a model

theorem binary_cover_attained {L : Space ι} {s : Finset (Vector ι)} (opt : Optimal L s) (t : Vector ι) :
    ∃ (I : Type) (_ : Fintype I) (fs : I → CNF ι),
      Fintype.card I = 2 ^ (finrank BitField L - s.card) ∧
      (∀ i r, r ∈ fs i → r.length ≤ 2) ∧
      ∀ x, coset L t x ↔ ∃ i, (fs i).eval (writeBits x) = true := by
  obtain ⟨I,fi,P,size,cover,closed⟩ := cover_attained opt t
  let fs (i : I) := hull (fun a => P i (readBits a))
  refine ⟨I,fi,fs,size,fun i r hr => (mem_hull.mp hr).1,?_⟩
  intro x
  rw [cover]
  apply exists_congr
  intro i
  exact (by simpa only [fs,read_write] using
    (hull_exact ((stable_iff_majority (P i)).mp (closed i)) (writeBits x)).symm)

def projected {V : Type} (f : CNF V) (keep : ι → V) (x : Vector ι) : Prop :=
  ∃ a : V → Bool, f.eval a = true ∧ ∀ i, a (keep i) = writeBits x i

omit [Fintype ι] in
theorem projected_stable {V : Type} (f : CNF V) (keep : ι → V)
    (thin : ∀ r ∈ f, r.length ≤ 2) : Stable (projected f keep) := by
  refine (stable_iff_majority (projected f keep)).mpr ?_
  rintro a b c ⟨x,hx,ax⟩ ⟨y,hy,by'⟩ ⟨z,hz,cz⟩
  refine ⟨fun j => BoundaryStates.majority (x j) (y j) (z j),
    BinaryCoreSummary.widthTwo_majority f thin x y z hx hy hz,?_⟩
  intro i
  change BoundaryStates.majority (x (keep i)) (y (keep i)) (z (keep i)) =
    writeBits (readBits (fun j => BoundaryStates.majority (a j) (b j) (c j))) i
  simp only [write_read] at ax by' cz ⊢
  rw [ax,by',cz]

theorem projected_binary_cover_lower {L : Space ι} {s : Finset (Vector ι)} (opt : Optimal L s)
    (t : Vector ι) {I V : Type} [Fintype I] (fs : I → CNF V) (keep : I → ι → V)
    (thin : ∀ i r, r ∈ fs i → r.length ≤ 2)
    (exact' : ∀ x, coset L t x ↔ ∃ i, projected (fs i) (keep i) x) :
    2 ^ (finrank BitField L - s.card) ≤ Fintype.card I :=
  cover_lower opt t _ (fun i x hx => (exact' x).mpr ⟨i,hx⟩) (fun x => (exact' x).mp)
    (fun i => projected_stable (fs i) (keep i) (thin i))

end CanonicalResidual.AffineBinaryCover
