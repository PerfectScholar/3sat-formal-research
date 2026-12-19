import ResidualChoiceHallNative

/-! The ordinary incidence core reserves any supplied names before finding private witnesses. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset
open ConflictTransversal (Vertex)
open ConflictTransversal.ClassRelaxation (Color Input)
open ChoiceCapacity
open ChoiceCapacity.HallCore (gap neighbors Maximum)
open ChoiceCapacity.Transversal.Deficit (measure menu blocked within)
open ChoiceCapacity.Transversal.Deficit.HallProbe (colors within_hall fullCore core_exact)

abbrev Problem := CNF Nat × List Nat

def vertex (names : List Nat) (v : Nat) : Vertex := (0,names.findIdx (· == v))

private theorem recover (names : List Nat) {v : Nat} (used : v ∈ names) :
    names[ (vertex names v).2 ]? = some v := by
  have found : ∃ n ∈ names, (n == v) = true := ⟨v,used,by simp⟩
  rw [vertex,List.findIdx_getElem?_eq_getElem_of_exists found]
  have yes := List.findIdx_getElem (p := fun x => x == v) (w := List.findIdx_lt_length_of_exists found)
  exact congrArg some (beq_iff_eq.mp yes)

theorem vertex_inj {names : List Nat} {u v : Nat} (hu : u ∈ names) (hv : v ∈ names)
    (same : vertex names u = vertex names v) : u = v := by
  have h := recover names hu
  rw [same,recover names hv] at h
  exact (Option.some.inj h).symm

def rowEncoding (p : List Nat × Clause Nat) : List Vertex :=
  p.2.map fun l => vertex p.1 l.1

def rowsEncoding (p : List Nat × CNF Nat) : List (List Vertex) :=
  p.2.map fun r => rowEncoding (p.1,r)

def labelEncoding (p : List Nat × List Nat) : List (Vertex × Color) :=
  (p.1.filter fun v => !p.2.contains v).map fun v => (vertex p.1 v,Sum.inl v)

def encode (p : Problem) : Input :=
  let all := p.1.distinctVars
  ((rowsEncoding (all,p.1),[]),labelEncoding (all,p.2))

abbrev Index (p : Problem) := ChoiceCapacity.Transversal.At (encode p)

theorem encode_length (p : Problem) : (encode p).1.1.length = p.1.length := by
  simp [encode,rowsEncoding]

def rowAt (p : Problem) (i : Index p) : Clause Nat := p.1[i.val]'(encode_length p ▸ i.isLt)

theorem row_color {p : Problem} (i : Index p) (c : Color) :
    c ∈ colors (encode p) i ↔ ∃ v, c = Sum.inl v ∧ v ∉ p.2 ∧
      ∃ b : Bool, (v,b) ∈ rowAt p i := by
  have read : (encode p).1.1[i.val] = rowEncoding (p.1.distinctVars,rowAt p i) := by
    simp [encode,rowsEncoding,rowAt]
  constructor
  · intro used
    obtain ⟨⟨x,color⟩,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp used)
    obtain ⟨labeled,present⟩ := List.mem_filter.mp hx
    change (x,color) ∈ labelEncoding (p.1.distinctVars,p.2) at labeled
    obtain ⟨v,free,equal⟩ := List.mem_map.mp labeled
    obtain rfl := (Prod.mk.inj equal).1.symm
    obtain rfl := (Prod.mk.inj equal).2.symm
    obtain ⟨vLive,away⟩ := List.mem_filter.mp free
    have memRow : vertex p.1.distinctVars v ∈ rowEncoding (p.1.distinctVars,rowAt p i) := by
      have seen := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp present).1
      rwa [read] at seen
    obtain ⟨⟨w,b⟩,seen,same⟩ := List.mem_map.mp memRow
    have wLive : w ∈ p.1.distinctVars := CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨rowAt p i,List.getElem_mem _,b,seen⟩)
    have hv : w = v := vertex_inj wLive vLive same
    subst w
    have missing : v ∉ p.2 := by
      intro h
      rw [List.contains_iff_mem.mpr h] at away
      exact Bool.false_ne_true away
    exact ⟨v,rfl,missing,b,seen⟩
  · rintro ⟨v,rfl,away,b,seen⟩
    have live : v ∈ p.1.distinctVars := CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨rowAt p i,List.getElem_mem _,b,seen⟩)
    have label : (vertex p.1.distinctVars v,Sum.inl v) ∈ labelEncoding (p.1.distinctVars,p.2) := by
      apply List.mem_map_of_mem
      exact List.mem_filter.mpr ⟨live,by
        have no : p.2.contains v = false := Bool.eq_false_iff.mpr (fun h => away (List.contains_iff_mem.mp h))
        simp only [no,Bool.not_false]⟩
    have has : vertex p.1.distinctVars v ∈ (encode p).1.1[i.val] := by
      rw [read]
      exact List.mem_map_of_mem (f := fun l : Literal Nat => vertex p.1.distinctVars l.1) seen
    apply List.mem_toFinset.mpr
    refine List.mem_map.mpr ⟨(vertex p.1.distinctVars v,Sum.inl v),?_,rfl⟩
    apply List.mem_filter.mpr
    exact ⟨label,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,rfl⟩⟩

theorem measure_max (q : Input) :
    ∃ d : Nat, measure q q.1.1.length = some d ∧ Maximum (colors q) (d : Int) := by
  classical
  have feasible : within q q.1.1.length = true := (within_hall q _).mpr (by
    intro s
    have max := Finset.card_le_univ s
    simp only [ChoiceCapacity.Transversal.At,Fintype.card_fin] at max
    unfold gap
    omega)
  cases hit : measure q q.1.1.length with
  | none =>
    have fail := List.find?_eq_none.mp hit q.1.1.length (List.mem_range.mpr (by omega))
    exact (fail feasible).elim
  | some d =>
    have found := List.find?_some (p := within q) hit
    have maximal := (within_hall q d).mp found
    refine ⟨d,rfl,maximal,?_⟩
    by_cases zero : d = 0
    · exact ⟨∅,by simp [zero,gap,neighbors]⟩
    · have fact := List.find?_eq_some_iff_getElem.mp hit
      obtain ⟨_,i,hi,atI,before⟩ := fact
      simp only [List.getElem_range] at atI
      have below : d-1 < i := by omega
      have lower : (!within q (d-1)) = true := by simpa only [List.getElem_range] using before (d-1) below
      have none : ¬ (∀ s, gap (colors q) s ≤ ((d-1 : Nat) : Int)) := by
        intro fits
        rw [(within_hall q (d-1)).mpr fits] at lower
        exact Bool.false_ne_true lower
      push Not at none
      obtain ⟨s,greater⟩ := none
      have upper := maximal s
      exact ⟨s,by omega⟩

def indices (p : Problem) : List Nat := fullCore (encode p)

def retain (p : CNF Nat × List Nat) : CNF Nat :=
  (p.1.zipIdx.filter fun q => p.2.contains q.2).map Prod.fst

def trim (p : Problem) : CNF Nat := retain (p.1,indices p)

theorem index_characterization (p : Problem) :
    ∃ d : Nat, ∃ s : Finset (Index p), (∀ t, gap (colors (encode p)) t ≤ (d : Int)) ∧
      gap (colors (encode p)) s = (d : Int) ∧
      (∀ t, gap (colors (encode p)) t = (d : Int) → s ⊆ t) ∧
      ∀ i : Index p, (i.val ∈ indices p ↔ i ∈ s) := by
  obtain ⟨d,probe,maximum⟩ := measure_max (encode p)
  obtain ⟨s,attains,least⟩ := HallCore.exists_least maximum
  refine ⟨d,s,maximum.1,attains,least,?_⟩
  intro i
  simp only [indices,fullCore,probe,Option.map_some,Option.getD_some]
  exact core_exact maximum.1 attains least i

theorem trim_rows {p : Problem} {r : Clause Nat} :
    r ∈ trim p ↔ ∃ i : Index p, i.val ∈ indices p ∧ rowAt p i = r := by
  constructor
  · intro h
    obtain ⟨⟨row,j⟩,found,rfl⟩ := List.mem_map.mp h
    obtain ⟨used,yes⟩ := List.mem_filter.mp found
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp used)
    exact ⟨⟨j,(encode_length p).symm ▸ inside⟩,List.contains_iff_mem.mp yes,eq⟩
  · rintro ⟨i,yes,rfl⟩
    exact List.mem_map.mpr ⟨(rowAt p i,i.val),List.mem_filter.mpr
      ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _),List.contains_iff_mem.mpr yes⟩,rfl⟩

theorem trim_subset (p : Problem) : trim p ⊆ p.1 := by
  intro r h
  obtain ⟨i,_,rfl⟩ := trim_rows.mp h
  exact List.getElem_mem _

end CanonicalResidual.CNFPinHall
