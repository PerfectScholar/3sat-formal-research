import ResidualFanoRectangleFold

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Projection (packet hasRow matchRow matchRow_exact)
open Phase.EqualPair.Recovery (recover_encoded)

set_option maxHeartbeats 2550000
set_option maxRecDepth 7500

abbrev Input := CNF Nat × Core

def columnPorts (q : Index × Opposite) : List Nat :=
  (completions (q.1,q.2.1)).filter fun p => q.1.contains (q.2.2,p)

def findPorts (q : Index × Core) : Ports :=
  (columnPorts (q.1,firstEdges q.2),columnPorts (q.1,secondEdges q.2),
    columnPorts (q.1,thirdEdges q.2))

def rawBank (q : Input) : Bank := (q.2,findPorts (index (GlobalCut.recover q.1),q.2))

def leftover (q : CNF Nat × CNF Nat) : CNF Nat := q.1.filter fun r => !hasRow (q.2,r)

def applyBank (q : CNF Nat × Bank) : CNF Nat :=
  if active q.2.2 then leftover (q.1,region q.2) ++ folded q.2 else q.1

def preprocess (q : Input) : CNF Nat := applyBank (q.1,rawBank q)

theorem columnPorts_iff {idx : Index} {opposed : Opposite} {x : Nat} :
    x ∈ columnPorts (idx,opposed) ↔ (opposed.1,x) ∈ idx ∧ (opposed.2,x) ∈ idx := by
  simp only [columnPorts,List.mem_filter,completion_iff,List.contains_iff_mem]

private theorem rotate_entry {data : Rows} {a b c : Nat}
    (seen : ((a,b),c) ∈ index data) : ((b,c),a) ∈ index data := by
  obtain ⟨r,hr,tag⟩ := List.mem_flatMap.mp seen
  refine List.mem_flatMap.mpr ⟨r,hr,?_⟩
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> simp [emit] at tag
  rcases tag with h | h | h | h | h | h <;>
    rcases h with ⟨⟨rfl,rfl⟩,rfl⟩ <;> simp [emit]

theorem recognized_packet {data : Rows} {k : Core} {u v w : Nat} :
    valid (index data,site k (u,v,w)) = true ↔
      u ∈ (findPorts (index data,k)).1 ∧ v ∈ (findPorts (index data,k)).2.1 ∧
        w ∈ (findPorts (index data,k)).2.2 := by
  obtain ⟨⟨a,b,c⟩,d⟩ := k
  simp only [valid,site,requirements,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    List.contains_iff_mem,findPorts,columnPorts_iff,firstEdges,secondEdges,thirdEdges]
  exact ⟨fun ⟨hAB,hUC,hAC,hBD,hAD,hBC⟩ => ⟨⟨hAB,rotate_entry hUC⟩,⟨hAC,hBD⟩,⟨hAD,hBC⟩⟩,
    fun ⟨⟨hAB,hCD⟩,⟨hAC,hBD⟩,⟨hAD,hBC⟩⟩ =>
      ⟨hAB,rotate_entry (rotate_entry hCD),hAC,hBD,hAD,hBC⟩⟩

private theorem entailsRegion {q : Input} (good : active (rawBank q).2 = true)
    {a : Nat → Bool} (model : q.1.eval a = true) : (region (rawBank q)).eval a = true := by
  apply (region_packets good a).mpr
  intro u hu v hv w hw
  exact checked_packet (recognized_packet.mpr ⟨hu,hv,hw⟩) model

theorem leftover_exact {f g : CNF Nat} {a : Nat → Bool}
    (entailed : f.eval a = true → g.eval a = true) :
    f.eval a = true ↔ (leftover (f,g)).eval a = true ∧ g.eval a = true := by
  constructor
  · intro model
    exact ⟨(CNF.eval_eq_true_iff ..).mpr
      (fun r hr => (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mp hr).1),entailed model⟩
  · rintro ⟨outside,inside⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    cases same : hasRow (g,r) with
    | false =>
      exact (CNF.eval_eq_true_iff ..).mp outside r (List.mem_filter.mpr ⟨hr,by simp [same]⟩)
    | true =>
      obtain ⟨row,inRegion,matched⟩ := List.any_eq_true.mp same
      exact (matchRow_exact matched a).mp ((CNF.eval_eq_true_iff ..).mp inside row inRegion)

theorem preprocess_exact (q : Input) (a : Nat → Bool) :
    (preprocess q).eval a = true ↔ q.1.eval a = true := by
  by_cases h : active (rawBank q).2 = true
  · unfold preprocess applyBank
    rw [ite_eq_left h,CNF.eval_append,Bool.and_eq_true,fold_exact h]
    exact (leftover_exact (entailsRegion h)).symm
  · simp [preprocess,applyBank,h]

private def columnData (q : Opposite × List Nat) : Rows :=
  q.2.flatMap fun p => rowPair (p,q.1)

def regionData (q : Bank) : Rows :=
  columnData (firstEdges q.1,q.2.1) ++ columnData (secondEdges q.1,q.2.2.1) ++
    columnData (thirdEdges q.1,q.2.2.2)

private theorem column_encoding (q : Opposite × List Nat) :
    column q = encodeRows (columnData q) := by
  unfold column columnData pairRows encodeRows
  exact List.flatMap_assoc.symm

theorem region_encoding (q : Bank) : region q = encodeRows (regionData q) := by
  simp only [region,regionData,column_encoding,encodeRows,List.flatMap_append]

theorem data_width (q : Bank) : ∀ r ∈ regionData q,r.length = 3 := by
  have column_wide (scope : Opposite) (ps : List Nat) :
      ∀ r ∈ columnData (scope,ps), r.length = 3 := by
    intro r hr
    obtain ⟨p,_,row⟩ := List.mem_flatMap.mp hr
    simp only [rowPair,List.mem_cons,List.not_mem_nil,or_false] at row
    rcases row with rfl | rfl <;> rfl
  intro r hr
  simp only [regionData,List.mem_append] at hr
  rcases hr with (fromU | fromV) | fromW
  · exact column_wide _ _ _ fromU
  · exact column_wide _ _ _ fromV
  · exact column_wide _ _ _ fromW

private theorem supported {opposed : Opposite} {ps : List Nat} {data : Rows}
    (within : columnData (opposed,ps) ⊆ data) {p : Nat} (used : p ∈ ps) :
    p ∈ columnPorts (index data,opposed) := by
  apply columnPorts_iff.mpr
  have pair {r : List Nat} (row : r ∈ rowPair (p,opposed)) : r ∈ data :=
    within (List.mem_flatMap.mpr ⟨p,used,row⟩)
  exact ⟨List.mem_flatMap.mpr ⟨[p,opposed.1.1,opposed.1.2],pair (by simp [rowPair]),by simp [emit]⟩,
    List.mem_flatMap.mpr ⟨[p,opposed.2.1,opposed.2.2],pair (by simp [rowPair]),by simp [emit]⟩⟩

def source (base : CNF Nat) (k : Core) (p : Ports) : CNF Nat := base ++ region (k,p)

theorem original_ports {base : CNF Nat} (binary : LocalBinary.Binary base) (k : Core) (p : Ports) :
    p.1 ⊆ (rawBank (source base k p,k)).2.1 ∧
    p.2.1 ⊆ (rawBank (source base k p,k)).2.2.1 ∧
    p.2.2 ⊆ (rawBank (source base k p,k)).2.2.2 := by
  have recovered : GlobalCut.recover (source base k p) = regionData (k,p) := by
    rw [source,region_encoding]
    exact recover_encoded base _ binary (data_width _)
  simp only [rawBank,findPorts,recovered]
  exact ⟨fun _ used => supported (fun _ h => List.mem_append_left _ (List.mem_append_left _ h)) used,
    fun _ used => supported (fun _ h => List.mem_append_left _ (List.mem_append_right _ h)) used,
    fun _ used => supported (fun _ h => List.mem_append_right _ h) used⟩

theorem buffered_active {base : CNF Nat} (binary : LocalBinary.Binary base) {k : Core} {p : Ports}
    (good : active p = true) : active (rawBank (source base k p,k)).2 = true := by
  have broader := original_ports binary k p
  refine (active_iff _).mpr ⟨?_,?_,?_⟩
  · intro empty
    have missing : p.1 = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun x used => List.not_mem_nil (empty ▸ broader.1 used))
    exact ((active_iff _).mp good).1 missing
  · intro empty
    have missing : p.2.1 = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun x used => List.not_mem_nil (empty ▸ broader.2.1 used))
    exact ((active_iff _).mp good).2.1 missing
  · intro empty
    have missing : p.2.2 = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun x used => List.not_mem_nil (empty ▸ broader.2.2 used))
    exact ((active_iff _).mp good).2.2 missing

private theorem region_subset {k : Core} {p q : Ports}
    (first : p.1 ⊆ q.1) (second : p.2.1 ⊆ q.2.1) (third : p.2.2 ⊆ q.2.2) :
    region (k,p) ⊆ region (k,q) := by
  have column_subset {o : Opposite} {ps qs : List Nat} (more : ps ⊆ qs) :
      column (o,ps) ⊆ column (o,qs) := by
    intro r hr
    obtain ⟨n,hn,uses⟩ := List.mem_flatMap.mp hr
    exact List.mem_flatMap.mpr ⟨n,more hn,uses⟩
  intro r hr
  simp only [region,List.mem_append] at hr ⊢
  rcases hr with (u | v) | w
  · exact Or.inl (Or.inl (column_subset first u))
  · exact Or.inl (Or.inr (column_subset second v))
  · exact Or.inr (column_subset third w)

private theorem match_self (r : Clause Nat) : matchRow (r,r) = true := by
  have contained : r.all r.contains = true :=
    List.all_eq_true.mpr (fun _ h => List.contains_iff_mem.mpr h)
  simp [matchRow,contained]

theorem family_leftover_binary {base : CNF Nat} (binary : LocalBinary.Binary base)
    (k : Core) (p : Ports) :
    LocalBinary.Binary (leftover (source base k p,region (rawBank (source base k p,k)))) := by
  intro r selected
  obtain ⟨used,kept⟩ := List.mem_filter.mp selected
  rcases List.mem_append.mp used with outer | inside
  · exact binary _ outer
  · have broader := original_ports binary k p
    have found : r ∈ region (rawBank (source base k p,k)) :=
      region_subset broader.1 broader.2.1 broader.2.2 inside
    have hit : hasRow (region (rawBank (source base k p,k)),r) = true :=
      List.any_eq_true.mpr ⟨r,found,match_self r⟩
    simp [hit] at kept

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle
