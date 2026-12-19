import ModThreeResidueLocalPackets

/-! Compose local exact-one lifts by identifying only their boundary names.
Each occurrence receives its own interval of auxiliary names. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods
open Counting (Models columns sumAt)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw.Packet
  (triples)

set_option maxHeartbeats 5100000
set_option maxRecDepth 20000

structure Cell where
  x : Nat
  y : Nat
  z : Nat
  pole : F

def readCell (cs : List Cell) (k : Nat) : Cell := cs.getD k ⟨0,0,0,0⟩

def Scoped (n : Nat) (c : Cell) : Prop :=
  c.x < n ∧ c.y < n ∧ c.z < n ∧ c.x ≠ c.y ∧ c.x ≠ c.z ∧ c.y ≠ c.z

def Valid (n : Nat) (cs : List Cell) : Prop := ∀ k < cs.length,Scoped n (readCell cs k)

def accepts (cs : List Cell) (a : Nat → Bool) : Prop :=
  ∀ k < cs.length,let c := readCell cs k; Allowed c.pole (a c.x) (a c.y) (a c.z)

def rename (n k : Nat) (c : Cell) (i : Nat) : Nat :=
  if i == boundaryName c.pole 0 then c.x
  else if i == boundaryName c.pole 1 then c.y
  else if i == boundaryName c.pole 2 then c.z
  else n + 128*k + i

def packet (n k : Nat) (c : Cell) : CNF Nat :=
  (positivePacket c.pole).relabel (rename n k c)

def assemble (n : Nat) (cs : List Cell) : CNF Nat :=
  (List.range cs.length).flatMap (fun k => packet n k (readCell cs k))

def combine {α : Type} (n : Nat) (a : Nat → α) (localValues : Nat → Nat → α) (i : Nat) : α :=
  if i < n then a i else localValues ((i-n)/128) ((i-n)%128)

theorem name_ne : ∀ p : F,boundaryName p 0 ≠ boundaryName p 1 ∧
    boundaryName p 0 ≠ boundaryName p 2 ∧ boundaryName p 1 ≠ boundaryName p 2 := by
  decide +kernel

theorem live_bound : ∀ p : F,((positivePacket p).vars.all (fun i => i < 128)) = true := by
  decide +kernel

theorem rename_x (n k : Nat) (c : Cell) : rename n k c (boundaryName c.pole 0) = c.x := by
  simp [rename]

theorem rename_y (n k : Nat) (c : Cell) : rename n k c (boundaryName c.pole 1) = c.y := by
  simp [rename,Ne.symm (name_ne c.pole).1]

theorem rename_z (n k : Nat) (c : Cell) : rename n k c (boundaryName c.pole 2) = c.z := by
  simp [rename,Ne.symm (name_ne c.pole).2.1,Ne.symm (name_ne c.pole).2.2]

theorem rename_inj {n k : Nat} {c : Cell} (h : Scoped n c) :
    ∀ {i j : Nat},rename n k c i = rename n k c j → i = j := by
  obtain ⟨hx,hy,hz,xy,xz,yz⟩ := h
  intro i j eq
  unfold rename at eq
  repeat' (split at eq)
  all_goals simp only [beq_iff_eq] at *; omega

theorem combine_boundary {α : Type} {n : Nat} (a : Nat → α) (v : Nat → Nat → α)
    {i : Nat} (hi : i < n) : combine n a v i = a i := ite_eq_left hi

theorem combine_aux {α : Type} (n k : Nat) (a : Nat → α) (v : Nat → Nat → α)
    {j : Nat} (hj : j < 128) : combine n a v (n+128*k+j) = v k j := by
  have big : ¬n + 128*k+j < n := by omega
  have endIndex : n+128*k+j-n = 128*k+j := by omega
  rw [combine,ite_eq_right big,endIndex,show (128*k+j)/128 = k by omega,show (128*k+j)%128 = j by omega]

theorem combine_reads {α : Type} {n k : Nat} {c : Cell} (b : Scoped n c)
    {a : Nat → α} {v : Nat → Nat → α}
    (x : v k (boundaryName c.pole 0) = a c.x)
    (y : v k (boundaryName c.pole 1) = a c.y)
    (z : v k (boundaryName c.pole 2) = a c.z)
    {i : Nat} (fit : i < 128) :
    combine n a v (rename n k c i) = v k i := by
  by_cases ox : i = boundaryName c.pole 0
  · rw [ox,rename_x,combine_boundary a v b.1,x]
  by_cases oy : i = boundaryName c.pole 1
  · rw [oy,rename_y,combine_boundary a v b.2.1,y]
  by_cases oz : i = boundaryName c.pole 2
  · rw [oz,rename_z,combine_boundary a v b.2.2.1,z]
  · simpa [rename,ox,oy,oz] using combine_aux n k a v fit

theorem packet_shape {n k : Nat} {c : Cell} (h : Scoped n c) :
    (packet n k c).IsExactThreeDistinct ∧ OneSAT.positiveCheck (packet n k c) = true := by
  have src := positive_packet_shape c.pole
  refine ⟨fun r hr => ?_,(OneSAT.positiveCheck_iff _).mpr (fun r hr l hl => ?_)⟩
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have shape := src.1 s hs
    refine ⟨by simpa using shape.1,?_⟩
    simp only [Clause.relabel,List.map_map]
    have same : (Prod.fst ∘ Prod.map (rename n k c) (id : Bool → Bool)) =
        rename n k c ∘ Prod.fst := rfl
    rw [same,← List.map_map]
    exact shape.2.map (fun _ _ eq => rename_inj h eq)
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨literal,used,rfl⟩ := List.mem_map.mp hl
    exact (OneSAT.positiveCheck_iff _).mp src.2 s hs literal used

theorem assemble_shape {n : Nat} {cs : List Cell} (valid : Valid n cs) :
    (assemble n cs).IsExactThreeDistinct ∧ OneSAT.positiveCheck (assemble n cs) = true := by
  refine ⟨fun r used => ?_,(OneSAT.positiveCheck_iff _).mpr (fun r used l hl => ?_)⟩
  · obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp used
    exact (packet_shape (valid k (List.mem_range.mp hk))).1 _ h
  · obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp used
    exact (OneSAT.positiveCheck_iff _).mp (packet_shape (valid k (List.mem_range.mp hk))).2 _ h _ hl

theorem packet_restrict {n k : Nat} {c : Cell} {a : Nat → Bool}
    (model : (packet n k c).evalOne a = true) : Allowed c.pole (a c.x) (a c.y) (a c.z) := by
  apply (positive_packet_exact c.pole _ _ _).mpr
  exact ⟨a ∘ rename n k c,congrArg a (rename_x n k c),congrArg a (rename_y n k c),
    congrArg a (rename_z n k c),by rwa [packet,CNF.evalOne_relabel] at model⟩

theorem assembled_restrict {n : Nat} {cs : List Cell} {a : Nat → Bool}
    (model : (assemble n cs).evalOne a = true) : accepts cs a := by
  intro k hk
  exact packet_restrict ((CNF.evalOne_flatMap_eq_true_iff _ _ _).mp model k (List.mem_range.mpr hk))

theorem assembled_extend {n : Nat} {cs : List Cell} (valid : Valid n cs) {a : Nat → Bool}
    (good : accepts cs a) :
    ∃ b : Nat → Bool,(∀ i < n,b i = a i) ∧ (assemble n cs).evalOne b = true := by
  classical
  have get (k : Nat) (hk : k < cs.length) := (positive_packet_exact (readCell cs k).pole _ _ _).mp (good k hk)
  let localValues (k : Nat) : Nat → Bool :=
    if hk : k < cs.length then Classical.choose (get k hk) else fun _ => false
  let b := combine n a localValues
  refine ⟨b,fun i hi => combine_boundary _ _ hi,?_⟩
  apply (CNF.evalOne_flatMap_eq_true_iff _ _ _).mpr
  intro k used
  have hk := List.mem_range.mp used
  let c := readCell cs k
  have localSpec := Classical.choose_spec (get k hk)
  have defLocal : localValues k = Classical.choose (get k hk) := dite_eq_left hk
  rw [← defLocal] at localSpec
  rw [packet,CNF.evalOne_relabel]
  have same : (positivePacket c.pole).evalOne (b ∘ rename n k c) =
      (positivePacket c.pole).evalOne (localValues k) := by
    apply CNF.evalOne_congr
    intro i hi
    exact combine_reads (valid k hk) localSpec.1 localSpec.2.1 localSpec.2.2.1
      (of_decide_eq_true (List.all_eq_true.mp (live_bound c.pole) i hi))
  exact same.trans localSpec.2.2.2

theorem assembled_exact {n : Nat} {cs : List Cell} (valid : Valid n cs) :
    (assemble n cs).OneSatisfiable ↔ ∃ a : Nat → Bool,accepts cs a := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,assembled_restrict ha⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,good⟩ := assembled_extend valid ha
    exact ⟨b,good⟩

theorem assembled_boolean_unique {n : Nat} {cs : List Cell} (valid : Valid n cs)
    {a b : Nat → Bool} (ma : (assemble n cs).evalOne a = true)
    (mb : (assemble n cs).evalOne b = true) (same : ∀ i < n,a i = b i) :
    ∀ v ∈ (assemble n cs).vars,a v = b v := by
  intro v used
  obtain ⟨r,hr,sign,lit⟩ := CNF.mem_vars.mp used
  obtain ⟨k,range,inPacket⟩ := List.mem_flatMap.mp hr
  have hk := List.mem_range.mp range
  let c := readCell cs k
  have vIn : v ∈ (packet n k c).vars := CNF.mem_vars.mpr ⟨r,inPacket,sign,lit⟩
  rw [packet,CNF.vars_relabel] at vIn
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp vIn
  have localA : (positivePacket c.pole).evalOne (a ∘ rename n k c) = true := by
    have model := (CNF.evalOne_flatMap_eq_true_iff _ _ _).mp ma k range
    rwa [packet,CNF.evalOne_relabel] at model
  have localB : (positivePacket c.pole).evalOne (b ∘ rename n k c) = true := by
    have model := (CNF.evalOne_flatMap_eq_true_iff _ _ _).mp mb k range
    rwa [packet,CNF.evalOne_relabel] at model
  have ports := valid k hk
  refine positive_packet_boolean_unique c.pole _ _ localA localB (fun j => ?_) i hi
  fin_cases j
  · change a (rename n k c (boundaryName c.pole 0)) = b (rename n k c (boundaryName c.pole 0))
    rw [rename_x]
    exact same c.x ports.1
  · change a (rename n k c (boundaryName c.pole 1)) = b (rename n k c (boundaryName c.pole 1))
    rw [rename_y]
    exact same c.y ports.2.1
  · change a (rename n k c (boundaryName c.pole 2)) = b (rename n k c (boundaryName c.pole 2))
    rw [rename_z]
    exact same c.z ports.2.2.1

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue
