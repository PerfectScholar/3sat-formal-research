import ResidualChoiceFrontierLocalWitnessNative
import ResidualGuardedParityDelayedFactoredSyndrome

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.LocalWitness.Examples

open SemanticScope (overwrite bucket outside)
open PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome (words words_length words_nodup)

private def different (x y : Nat) : Table :=
  ([x,y],palette.flatMap fun a => (palette.filter fun b => a != b).map fun b => [a,b])

private theorem available (u : Value) : u ∈ palette := by
  cases u with
  | none => simp [palette]
  | some b => cases b <;> simp [palette]

private theorem different_eval (x y : Nat) (a : Assignment) :
    eval (different x y) a = true ↔ a x ≠ a y := by
  rw [eval,List.contains_iff_mem]
  constructor
  · intro h
    obtain ⟨p,_,hit⟩ := List.mem_flatMap.mp h
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
    have first : p = a x := (List.cons.inj eq).1
    have second : q = a y := (List.cons.inj (List.cons.inj eq).2).1
    have ne : p ≠ q := bne_iff_ne.mp (List.mem_filter.mp hq).2
    exact first ▸ second ▸ ne
  · intro distinct
    exact List.mem_flatMap.mpr ⟨a x,available _,List.mem_map.mpr
      ⟨a y,List.mem_filter.mpr ⟨available _,bne_iff_ne.mpr distinct⟩,rfl⟩⟩

def leaves (n : Nat) : List Nat := (List.range n).map Nat.succ
def star (n : Nat) : Network := (leaves n).map (different 0)

private theorem notCenter {n v : Nat} (hv : v ∈ leaves n) : v ≠ 0 := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
  exact Nat.succ_ne_zero _

private theorem leaves_nodup (n : Nat) : (leaves n).Nodup :=
  List.nodup_range.map Nat.succ_injective

private theorem bucket_star (n : Nat) : bucket (star n) 0 = star n := by
  apply List.filter_eq_self.mpr
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
  simp [different]

private theorem outside_star (n : Nat) : outside (star n) 0 = [] := by
  apply List.eq_nil_of_subset_nil
  intro t ht
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp (SemanticScope.mem_outside.mp ht).1
  exact ((SemanticScope.mem_outside.mp ht).2 List.mem_cons_self).elim

private theorem leftmost {n : Nat} (pos : 0 < n) : 1 ∈ leaves n :=
  List.mem_map.mpr ⟨0,List.mem_range.mpr pos,rfl⟩

def Omits (n : Nat) (a : Assignment) : Prop := ∃ c : Value,∀ v ∈ leaves n,a v ≠ c

theorem star_witness (n : Nat) (a : Assignment) :
    (∃ c : Value,Holds (star n) (overwrite a 0 c)) ↔ Omits n a := by
  constructor
  · rintro ⟨c,accepts⟩
    refine ⟨c,fun v hv => ?_⟩
    have need := (different_eval 0 v _).mp (accepts _ (List.mem_map_of_mem hv))
    have diff : c ≠ a v := by simpa [overwrite,notCenter hv] using need
    exact Ne.symm diff
  · rintro ⟨c,misses⟩
    refine ⟨c,?_⟩
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    have diff : c ≠ a v := Ne.symm (misses v hv)
    exact (different_eval ..).mpr (by simpa [overwrite,notCenter hv] using diff)

theorem star_emitted_count (n : Nat) : (emitted 3 0 (star n)).length = n^3 := by
  rw [emitted,List.length_map,triples_count,bucket_star]
  simp [star,leaves]

theorem star_localizes {n : Nat} (pos : 0 < n) :
    ∃ out,tryAt 3 (star n) 0 = some out ∧ ∀ a,Holds out a ↔ Omits n a := by
  have rank : ∀ t ∈ star n,t.1.length ≤ 1+1 := by
    intro t ht
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ht
    exact Nat.le_refl 2
  have used : 0 ∈ names (star n) :=
    mem_names.mpr ⟨different 0 1,List.mem_map_of_mem (leftmost pos),List.mem_cons_self⟩
  obtain ⟨out,hit⟩ := step_exists_of_rank rank used
  have ⟨_,fit,shape⟩ := tryAt_info hit
  refine ⟨out,hit,?_⟩
  intro a
  rw [shape,outside_star,List.append_nil]
  have keep : Holds (emitted 3 0 (star n)).dedup a ↔ Holds (emitted 3 0 (star n)) a := by simp [Holds]
  exact keep.trans ((emitted_exact fit a).trans (by rw [bucket_star]; exact star_witness n a))

theorem old_full_width_refuses {n work carry : Nat} (pos : 0 < n) (tooWide : work < n+1) :
    RowProjection.tryFactor work carry (star n) 0 = none := by
  have chosen : 0::leaves n ⊆ names (star n) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | leaf
    · exact mem_names.mpr ⟨different 0 1,List.mem_map_of_mem (leftmost pos),List.mem_cons_self⟩
    · exact mem_names.mpr ⟨different 0 v,List.mem_map_of_mem leaf,
        List.mem_cons_of_mem _ (List.mem_singleton_self v)⟩
  have distinct : (0::leaves n).Nodup :=
    List.nodup_cons.mpr ⟨fun h => notCenter h rfl,leaves_nodup n⟩
  have enough : n+1 ≤ (names (star n)).length := by
    simpa [leaves] using distinct.length_le_of_subset chosen
  cases h : RowProjection.tryFactor work carry (star n) 0 with
  | none => rfl
  | some out =>
    have cap := (RowProjection.tryFactor_info h).2.1
    rw [bucket_star] at cap
    omega

theorem star_full_table_lower {n : Nat} {t : Table} (header : t.1 = leaves n)
    (exactTable : ∀ a,eval t a = true ↔ Omits n a) : 2^n ≤ t.2.length := by
  let bs := (words n).map (List.map (Option.some : Bool → Value))
  have unique : bs.Nodup := (words_nodup n).map (List.map_injective_iff.mpr
    (fun _ _ same => Option.some.inj same))
  have sub : bs ⊆ t.2 := by
    intro w hw
    obtain ⟨bits,listed,rfl⟩ := List.mem_map.mp hw
    let a (v : Nat) : Value := some (bits.getD (v-1) false)
    have good : Omits n a := ⟨none,fun _ _ => by simp [a]⟩
    have len := (PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.words_exact n bits).mp listed
    have word : t.1.map a = bits.map (Option.some : Bool → Value) := by
      rw [header]
      apply List.ext_getElem
      · simp [leaves,len]
      · intro i hi hj
        have inBits : i < bits.length := by simpa using hj
        simp [a,leaves,List.getElem?_eq_getElem inBits]
    exact word ▸ (List.contains_iff_mem.mp ((exactTable a).mpr good))
  simpa [bs,words_length] using unique.length_le_of_subset sub

private def rainbow (v : Nat) : Value := if v = 1 then none else if v = 2 then some false else some true
private def copyValue (v : Nat) : Value := if v = 1 then some false else none

private theorem not_omits_rainbow : ¬ Omits 3 rainbow := by
  rintro ⟨x,miss⟩
  cases x with
  | none => exact miss 1 (by decide +kernel) rfl
  | some b =>
    cases b
    · exact miss 2 (by decide +kernel) rfl
    · exact miss 3 (by decide +kernel) rfl

private theorem recolor_omits {v : Nat} (used : v ∈ leaves 3) :
    Omits 3 (overwrite rainbow v (copyValue v)) := by
  refine ⟨rainbow v,?_⟩
  intro u hu
  change v ∈ [1,2,3] at used
  change u ∈ [1,2,3] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at used hu
  rcases used with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> decide +kernel

theorem ternary_relation_needs_more_than_binary (ts : Network)
    (rank : ∀ t ∈ ts,t.1.length ≤ 2)
    (exactNet : ∀ a,Holds ts a ↔ Omits 3 a) : False := by
  apply not_omits_rainbow
  apply (exactNet rainbow).mp
  intro t ht
  have missing : ∃ v ∈ leaves 3,v ∉ t.1 := by
    by_contra none
    push Not at none
    have size := (leaves_nodup 3).length_le_of_subset none
    have bound := rank t ht
    change 3 ≤ t.1.length at size
    omega
  obtain ⟨v,used,away⟩ := missing
  have valid := (exactNet (overwrite rainbow v (copyValue v))).mpr (recolor_omits used)
  have same : eval t rainbow = eval t (overwrite rainbow v (copyValue v)) := by
    apply eval_congr
    intro u hu
    have other : u ≠ v := fun eq => away (eq ▸ hu)
    simp [overwrite,other]
  exact same.trans (valid t ht)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 9000000 in
theorem concrete_local_verdicts :
    decideLocal 3 (star 4) = some true ∧ decideLocal 3 (([],[])::star 4) = some false := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.LocalWitness.Examples
