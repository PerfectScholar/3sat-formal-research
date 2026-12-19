import ResidualPhaseRelayChain

namespace CanonicalResidual.ProjectionWidth.RelayChain

open Cslib.Logic.PL
open BinaryAffine (Lit)
open RelayUnion (Arm Plan names internal boundary boundary_mem block taut frame)
open SharedRelay (touches touches_iff edge relay)

def removed (f : CNF Nat) (p : Plan) : CNF Nat := f.filter (touches (names p))

private theorem member_internal {p : Plan} {e : Arm} (he : e ∈ p) :
    e.1.1 ∈ internal p ∧ e.1.2 ∈ internal p :=
  ⟨List.mem_flatMap.mpr ⟨e,he,by simp⟩,List.mem_flatMap.mpr ⟨e,he,by simp⟩⟩

private theorem member_names {p : Plan} {l : Lit} (hl : l ∈ internal p) : l.1 ∈ names p :=
  List.mem_map_of_mem hl

private theorem arc_mem {p : Plan} {e : Arm} (he : e ∈ p) : edge e.1 ∈ block p :=
  List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := edge ∘ Prod.fst) he))

private theorem relay_mem {p : Plan} {e : Arm} (he : e ∈ p) : relay e.2 e.1 ∈ block p :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem he))

theorem block_removed {f : CNF Nat} {p : Plan} (isol : isolated f p = true) : block p ⊆ removed f p := by
  obtain ⟨live,_,_,old,_⟩ := isolated_spec isol
  intro r hr
  refine List.mem_filter.mpr ⟨old hr,touches_iff.mpr ?_⟩
  rcases List.mem_cons.mp hr with rfl | localRows
  · obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ live
    exact ⟨e.1.1,List.mem_map_of_mem he,member_names (member_internal he).1⟩
  · rcases List.mem_append.mp localRows with left | right
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp left
      refine ⟨Unate.flip e.1.1,List.mem_cons_self,?_⟩
      exact member_names (l := e.1.1) (member_internal he).1
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp right
      refine ⟨Unate.flip e.1.2,List.mem_cons_self,?_⟩
      exact member_names (l := e.1.2) (member_internal he).2

private theorem reserve_mem {ns : List Nat} {l : Lit} : l ∈ reserve ns ↔ l.1 ∈ ns := by
  constructor
  · intro h
    obtain ⟨n,hn,s⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at s
    rcases s with rfl | rfl <;> exact hn
  · intro h
    rcases l with ⟨n,sign⟩
    cases sign <;> exact List.mem_flatMap.mpr ⟨n,h,by simp⟩

private theorem reserve_unique {ns : List Nat} (unique : ns.Nodup) : (reserve ns).Nodup := by
  induction ns with
  | nil => simp [reserve]
  | cons n ns ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    change ((n,true) :: (n,false) :: reserve ns).Nodup
    simp [List.nodup_cons,reserve_mem,fresh,ih rest]

private theorem reserve_subset {f : CNF Nat} {p : Plan} (isol : isolated f p = true) :
    reserve (names p) ⊆ (removed f p).flatten := by
  intro l hl
  obtain ⟨k,hk,address⟩ := List.mem_map.mp (reserve_mem.mp hl)
  obtain ⟨e,he,which⟩ := List.mem_flatMap.mp hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at which
  have copy {v : Lit} (same : v.1 = l.1)
      (positive : v ∈ (removed f p).flatten) (negative : Unate.flip v ∈ (removed f p).flatten) :
      l ∈ (removed f p).flatten := by
    rcases v with ⟨n,t⟩
    rcases l with ⟨m,s⟩
    change n = m at same
    subst m
    cases t <;> cases s <;> first | exact positive | exact negative
  rcases which with rfl | rfl
  · apply copy address
    · exact List.mem_flatten.mpr ⟨_,block_removed isol List.mem_cons_self,List.mem_map_of_mem he⟩
    · exact List.mem_flatten.mpr ⟨_,block_removed isol (arc_mem he),List.mem_cons_self⟩
  · apply copy address
    · exact List.mem_flatten.mpr ⟨_,block_removed isol (arc_mem he),by simp [edge]⟩
    · exact List.mem_flatten.mpr ⟨_,block_removed isol (relay_mem he),List.mem_cons_self⟩

theorem split_paid_literals {f : CNF Nat} {p : Plan} (isol : isolated f p = true) :
    (split (names p) (boundary p)).flatten.Subperm (removed f p).flatten := by
  obtain ⟨_,unique,outside,_,_⟩ := isolated_spec isol
  have separated : ∀ l ∈ boundary p, l ∉ reserve (names p) := by
    intro l hl contradiction
    exact Bool.false_ne_true (outside.symm.trans (touches_iff.mpr ⟨l,hl,reserve_mem.mp contradiction⟩))
  have distinct : (boundary p ++ reserve (names p)).Nodup :=
    List.nodup_append.mpr ⟨List.nodup_dedup _,reserve_unique unique,
      fun l hl _ hb same => separated l hl (same.symm ▸ hb)⟩
  have source : boundary p ⊆ (removed f p).flatten := by
    intro l hl
    obtain ⟨e,he,yes⟩ := boundary_mem.mp hl
    exact List.mem_flatten.mpr ⟨_,block_removed isol (relay_mem he),List.mem_cons_of_mem _ yes⟩
  have both : boundary p ++ reserve (names p) ⊆ (removed f p).flatten :=
    fun _ hl => (List.mem_append.mp hl).elim (fun h => source h) (fun h => reserve_subset isol h)
  exact (split_literals _ _).trans (distinct.subperm both)

private def grouped (p : Plan) : Clause Nat := p.map (fun e => e.1.1) ++ p.map (fun e => e.1.2)

private theorem grouped_perm (p : Plan) : (internal p).Perm (grouped p) := by
  induction p with
  | nil => exact .nil
  | cons e p ih =>
    change (e.1.1 :: e.1.2 :: internal p).Perm (e.1.1 :: (p.map (fun e => e.1.1) ++ e.1.2 :: p.map (fun e => e.1.2)))
    exact (ih.cons e.1.2 |>.trans List.perm_middle.symm).cons e.1.1

private theorem block_unique {p : Plan} (unique : (names p).Nodup) : (block p).Nodup := by
  let localRows := p.map (edge ∘ Prod.fst) ++ p.map (fun e => relay e.2 e.1)
  let key (l : Lit) : Option Lit := some (Unate.flip l)
  have suffixKeys : localRows.map List.head? = (grouped p).map key := by
    simp only [localRows,grouped,List.map_append,List.map_map]
    rfl
  have inj : Function.Injective key := by
    intro x y same
    have equal := congrArg Unate.flip (Option.some.inj same)
    simpa only [BinaryAffine.flip_involutive] using equal
  have nodes : (grouped p).Nodup := (grouped_perm p).nodup_iff.mp (List.Nodup.of_map Prod.fst unique)
  have keyed : (localRows.map List.head?).Nodup := suffixKeys.symm ▸ nodes.map inj
  apply List.Nodup.of_map List.head?
  change (((p.map fun e => e.1.1).head?) :: localRows.map List.head?).Nodup
  refine List.nodup_cons.mpr ⟨?_,keyed⟩
  intro included
  rw [suffixKeys] at included
  obtain ⟨l,hl,whereAt⟩ := List.mem_map.mp included
  cases p with
  | nil => simp [grouped] at hl
  | cons e p =>
    have whereAt : Unate.flip l = e.1.1 := Option.some.inj whereAt
    have prior := (grouped_perm (e :: p)).mem_iff.mpr hl
    have left := (member_internal (p := e :: p) List.mem_cons_self).1
    have flipAddress := congrArg (fun t : Lit => t.1) whereAt
    have namesEqual : l.1 = e.1.1.1 := flipAddress
    have same := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique l prior _ left namesEqual
    have flip := congrArg Prod.snd (same ▸ whereAt)
    cases h : e.1.1.2 <;> simp [Unate.flip,h] at flip

theorem names_count (p : Plan) : (names p).length = 2*p.length := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have step : (names (e::p)).length = (names p).length+2 := by
      simp [names,internal,List.length_flatMap]
    rw [step,ih,List.length_cons]
    omega

theorem removed_count {f : CNF Nat} {p : Plan} (iso : isolated f p = true) :
    2*p.length+1 ≤ (removed f p).length := by
  have cnt := ((block_unique (isolated_spec iso).2.1).subperm (block_removed iso)).length_le
  simpa [block,Nat.two_mul,Nat.add_assoc] using cnt

private theorem boundary_count {p : Plan} (ends : ∀ e ∈ p, e.2.length ≤ 2) :
    (boundary p).length ≤ 2*p.length := by
  have bound : (p.flatMap Prod.snd).length ≤ 2*p.length := by
    induction p with
    | nil => simp
    | cons e p ih =>
      have head := ends e List.mem_cons_self
      have tail := ih (fun a ha => ends a (List.mem_cons_of_mem _ ha))
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      omega
  exact (List.dedup_sublist _).length_le.trans bound

theorem isolated_admissible_on_three {f : CNF Nat} {p : Plan} (iso : isolated f p = true)
    (wide : ∀ r ∈ f, r.length ≤ 3) : admissible f p = true := by
  have live : 1 ≤ p.length := List.length_pos_iff.mpr (isolated_spec iso).1
  have ends : ∀ e ∈ p, e.2.length ≤ 2 := by
    intro e he
    have row := wide _ ((isolated_spec iso).2.2.2.1 (relay_mem he))
    change e.2.length + 1 ≤ 3 at row
    omega
  have bound := boundary_count ends
  have enough : (boundary p).length ≤ (names p).length+3 := by rw [names_count]; omega
  have removedSize := removed_count iso
  have parts : (removed f p).length + (frame f p).length = f.length := by
    change (f.filter (touches (names p))).length +
      (f.filter (fun r => !touches (names p) r)).length = f.length
    simpa only [List.length_append] using (List.filter_append_perm (touches (names p)) f).length_eq
  have smaller : (output f p).length < f.length := by
    by_cases h : taut (boundary p) = true
    · rw [output,ite_eq_left h]
      omega
    · rw [output,ite_eq_right h,List.length_append,(split_width_count _ _ enough).2]
      omega
  simp only [admissible,iso,decide_eq_true enough,decide_eq_true smaller,Bool.or_true,Bool.and_self]

end CanonicalResidual.ProjectionWidth.RelayChain

#print axioms CanonicalResidual.ProjectionWidth.RelayChain.split_paid_literals
#print axioms CanonicalResidual.ProjectionWidth.RelayChain.isolated_admissible_on_three
