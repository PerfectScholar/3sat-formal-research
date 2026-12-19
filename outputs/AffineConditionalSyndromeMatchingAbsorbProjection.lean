import AffineConditionalSyndromeMatchingAbsorb

namespace BooleanWitnessAlgebra.Conditional.Syndrome.MatchingAbsorb

open Cslib Cslib.BitString Cslib.Algorithms.Lean.MaxFlow

set_option maxHeartbeats 2200000

theorem covers_erase_iff_forced {L R : Type} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]
    (G : L × R → Bool) (removed : Finset L) :
    (∀ demand : Finset L, Covers G (demand \ removed) ↔ Covers G demand) ↔
      (∀ u ∈ removed, Forced G u) := by
  classical
  constructor
  · intro safe u hu M largest
    by_contra missed
    let demand := insert u (matchedLeft M)
    have subset : demand \ removed ⊆ matchedLeft M := by
      intro v hv
      obtain ⟨used,kept⟩ := Finset.mem_sdiff.mp hv
      exact (Finset.mem_insert.mp used).resolve_left (fun eq => kept (eq ▸ hu))
    obtain ⟨N,good,all⟩ := (safe demand).mp ⟨M,largest.1,subset⟩
    have lower := Finset.card_le_card all
    have upper := largest.2 N good
    have count : demand.card = M.card + 1 := by
      change (insert u (matchedLeft M)).card = M.card + 1
      rw [Finset.card_insert_of_notMem missed,card_matchedLeft largest.1]
    rw [count,card_matchedLeft good] at lower
    omega
  · intro forced demand
    apply covers_congr
    intro u
    by_cases hu : u ∈ removed
    · exact .inr (forced u hu)
    · exact .inl (by simp [hu])

abbrev DemandAt {m : Nat} (z : Word m) := {i : Fin m // z i = true}

def demandSet (p : Board) (z : Word p.1) : Finset (Fin (side p)) :=
  Finset.univ.filter (fun i => ∃ h : i.val < p.1, z ⟨i.val,h⟩ = true)

def Owns (p : Board) (d : Word p.1) : Prop :=
  ∃ owner : DemandAt d → Fin p.2.length, Function.Injective owner ∧
    ∀ j, ∃ w ∈ p.2[(owner j).val], w.getD j.val.val false = true

private theorem edge_iff {p : Board} {i j : Fin (side p)} :
    graph p [] (i,j) = true ↔ ∃ _hi : i.val < p.1, ∃ hj : j.val < p.2.length,
      ∃ w ∈ p.2[j.val], w.getD i.val false = true := by
  simp only [graph,cell,List.contains_nil,Bool.not_false,Bool.and_true,Bool.and_eq_true,
    decide_eq_true_eq,List.any_eq_true]
  constructor
  · rintro ⟨⟨hi,hj⟩,w,used,hot⟩
    rw [List.getD_eq_getElem _ _ hj] at used
    exact ⟨hi,hj,w,used,hot⟩
  · rintro ⟨hi,hj,w,used,hot⟩
    rw [← List.getD_eq_getElem _ _ hj] at used
    exact ⟨⟨hi,hj⟩,w,used,hot⟩

theorem covers_iff_owners (p : Board) (d : Word p.1) :
    Covers (graph p []) (demandSet p d) ↔ Owns p d := by
  classical
  let left (i : DemandAt d) : Fin (side p) := Fin.castLE (Nat.le_add_right ..) i.val
  let right (j : Fin p.2.length) : Fin (side p) := Fin.castLE (Nat.le_add_left ..) j
  constructor
  · rintro ⟨M,ok,covers⟩
    have find (i : DemandAt d) :
        ∃ j : Fin p.2.length, (left i,right j) ∈ M ∧
          ∃ w ∈ p.2[j.val], w.getD i.val.val false = true := by
      have seen : left i ∈ demandSet p d := by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.val.isLt,i.property⟩
      obtain ⟨j,edge⟩ := mem_matchedLeft.mp (covers seen)
      obtain ⟨_,hj,w,used,hot⟩ := edge_iff.mp (ok.1 _ edge)
      exact ⟨⟨j.val,hj⟩,edge,w,used,hot⟩
    choose owner taken carries using find
    refine ⟨owner,?_,carries⟩
    intro a b same
    have eq := ok.2.2 (left a) (left b) (right (owner a)) (taken a) (same ▸ taken b)
    exact Subtype.ext (Fin.ext (congrArg (fun z : Fin (side p) => z.val) eq))
  · rintro ⟨owner,unique,carries⟩
    let edges := (Finset.univ : Finset (DemandAt d)).image (fun i => (left i,right (owner i)))
    have recover {a b : DemandAt d} (same : left a = left b) : a = b :=
      Subtype.ext (Fin.ext (congrArg (fun z : Fin (side p) => z.val) same))
    refine ⟨edges,⟨?_,?_,?_⟩,?_⟩
    · intro e used
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp used
      exact edge_iff.mpr ⟨i.val.isLt,(owner i).isLt,carries i⟩
    · intro u v₁ v₂ one two
      obtain ⟨a,_,first⟩ := Finset.mem_image.mp one
      obtain ⟨b,_,second⟩ := Finset.mem_image.mp two
      have same := recover ((congrArg Prod.fst first).trans (congrArg Prod.fst second).symm)
      exact (congrArg Prod.snd first).symm.trans (same ▸ congrArg Prod.snd second)
    · intro u₁ u₂ v one two
      obtain ⟨a,_,first⟩ := Finset.mem_image.mp one
      obtain ⟨b,_,second⟩ := Finset.mem_image.mp two
      have same := (congrArg Prod.snd first).trans (congrArg Prod.snd second).symm
      have eq := unique (Fin.ext (congrArg (fun z : Fin (side p) => z.val) same))
      exact (congrArg Prod.fst first).symm.trans (eq ▸ congrArg Prod.fst second)
    · intro u hu
      obtain ⟨_,hi,hot⟩ := Finset.mem_filter.mp hu
      let i : DemandAt d := ⟨⟨u.val,hi⟩,hot⟩
      exact mem_matchedLeft.mpr ⟨right (owner i),Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

def keepWord {m : Nat} (removed : List Nat) (v : Word m) : Word m :=
  fun j => v j && !removed.contains j.val

private theorem keep_add {m : Nat} (removed : List Nat) (x y : Word m) :
    keepWord removed (x+y) = keepWord removed x + keepWord removed y := by
  funext i
  change (x i + y i && !removed.contains i.val) =
    (x i && !removed.contains i.val) + (y i && !removed.contains i.val)
  cases removed.contains i.val
  · simp only [Bool.not_false,Bool.and_true]
  · simp only [Bool.not_true,Bool.and_false]
    rfl

def paint (m : Nat) (removed : List Nat) (v : Bits) : Bits :=
  (List.range m).map (fun j => v.getD j false && !removed.contains j)

@[simp] theorem paint_length (m : Nat) (removed : List Nat) (v : Bits) :
    (paint m removed v).length = m := by simp [paint]

theorem paint_read (m : Nat) (removed : List Nat) (v : Bits) :
    ofList m (paint m removed v) = keepWord removed (ofList m v) := by
  funext j
  have bound : j.val < (paint m removed v).length := by simp
  rw [ofList,List.getD_eq_getElem _ _ bound]
  simp only [paint,List.getElem_map,List.getElem_range,keepWord,ofList]

theorem paint_absorbed_cover (p : Board) (z : Word p.1) :
    Covers (graph p []) (demandSet p (keepWord (absorbed p) z)) ↔
      Covers (graph p []) (demandSet p z) := by
  apply covers_congr
  intro i
  by_cases inside : i.val < p.1
  · by_cases removed : i.val ∈ absorbed p
    · exact .inr ((mem_absorbed i inside).mp removed)
    · exact .inl (by simp [demandSet,keepWord,removed])
  · exact .inl (by simp [demandSet,inside])

theorem choices_iff_cover {m : Nat} {bs : Blocks} (z : Word m)
    (neutral : ∀ row ∈ bs, (List.replicate m false : Bits) ∈ row)
    (unit : ∀ w ∈ bs.flatten, UnitMatching.Lone w) :
    z ∈ choices m bs ↔ Covers (graph (m,bs) []) (demandSet (m,bs) z) := by
  let t := List.ofFn z
  let q : Instance := (t,bs)
  have len : t.length = m := List.length_ofFn
  have good : UnitMatching.Shape q := ⟨fun r hr => by
    simpa only [q,zeroWord,len] using neutral r hr,unit⟩
  have exactSum : RePair.HasSum q ↔ z ∈ choices m bs := by
    unfold RePair.HasSum
    change ofList t.length t ∈ choices t.length bs ↔ _
    rw [len]
    change ofList m (List.ofFn z) ∈ choices m bs ↔ _
    rw [ofList_ofFn]
  let demand (j : DemandAt z) : UnitMatching.Demand q := ⟨j.val.cast len.symm,by
    change t.getD j.val.val false = true
    rw [List.getD_eq_getElem _ _ (len.symm ▸ j.val.isLt)]
    simpa only [t,List.getElem_ofFn] using j.property⟩
  let back (j : UnitMatching.Demand q) : DemandAt z := ⟨j.val.cast len,by
    have atPos := j.property
    change (List.ofFn z).getD j.val.val false = true at atPos
    rw [List.getD_eq_getElem _ _ j.val.isLt,List.getElem_ofFn] at atPos
    exact atPos⟩
  have cert : UnitMatching.HasOwners q ↔ Owns (m,bs) z := by
    constructor
    · rintro ⟨f,unique,uses⟩
      exact ⟨fun j => f (demand j),
        fun _ _ eq => Subtype.ext (Fin.ext (congrArg (fun i : UnitMatching.Demand q => i.val.val) (unique eq))),
        fun j => uses (demand j)⟩
    · rintro ⟨f,unique,uses⟩
      exact ⟨fun j => f (back j),
        fun _ _ eq => Subtype.ext (Fin.ext (congrArg (fun i : DemandAt z => i.val.val) (unique eq))),
        fun j => uses (back j)⟩
  exact exactSum.symm.trans ((UnitMatching.owners_exact good).symm.trans
    (cert.trans (covers_iff_owners _ _).symm))

theorem ordinary_absorbs (q : Instance) (z : Word q.1.length) :
    let bs := MixedMatching.ordinary q
    let p := (q.1.length,bs)
    keepWord (absorbed p) z ∈ choices q.1.length bs ↔ z ∈ choices q.1.length bs := by
  dsimp only
  let bs := MixedMatching.ordinary q
  let p := (q.1.length,bs)
  have shape := MixedMatching.ordinary_shape q q.1
  have neutral : ∀ row ∈ bs, List.replicate q.1.length false ∈ row := by
    intro r hr
    simpa only [zeroWord,MixedMatching.remainder,length_listXor] using shape.1 r hr
  exact (choices_iff_cover (keepWord (absorbed p) z) neutral shape.2).trans
    ((paint_absorbed_cover p z).trans (choices_iff_cover z neutral shape.2).symm)

def paintBlocks (m : Nat) (removed : List Nat) (bs : Blocks) : Blocks :=
  bs.map fun r => (r.map (paint m removed)).eraseDupsBy (fun x y => decide (x=y))

theorem choices_paint (m : Nat) (removed : List Nat) (bs : Blocks) (z : Word m) :
    z ∈ choices m (paintBlocks m removed bs) ↔
      ∃ y ∈ choices m bs, keepWord removed y = z := by
  induction bs generalizing z with
  | nil =>
    change z = 0 ↔ ∃ y, y = 0 ∧ keepWord removed y = z
    have zero : keepWord removed (0 : Word m) = 0 := by
      funext j
      simp [keepWord,Bool.zero_eq_false]
    simp [zero,eq_comm]
  | cons r bs ih =>
    constructor
    · rintro ⟨v,hv,x,hx,rfl⟩
      have used : v ∈ (r.map (paint m removed)).eraseDupsBy (fun x y => decide (x=y)) := hv
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp used)
      obtain ⟨y,hy,rfl⟩ := (ih _).mp hx
      refine ⟨_,⟨u,hu,y,hy,rfl⟩,?_⟩
      rw [paint_read,keep_add]
    · rintro ⟨_,⟨u,hu,y,hy,rfl⟩,rfl⟩
      refine ⟨paint m removed u,List.mem_eraseDupsBy_eq.mpr (List.mem_map_of_mem hu),_,
        (ih _).mpr ⟨y,hy,rfl⟩,?_⟩
      rw [paint_read,keep_add]

def prepareWith (q : Instance) (removed : List Nat) : Instance :=
  let normal := MixedMatching.ordinary q
  (paint q.1.length removed q.1,paintBlocks q.1.length removed (MixedMatching.exceptional q) ++ normal)

def prepare (q : Instance) : Instance :=
  prepareWith q (absorbed (q.1.length,MixedMatching.ordinary q))

theorem combined (m : Nat) (bs cs : Blocks) (t : Word m) :
    t ∈ choices m (bs ++ cs) ↔ ∃ x ∈ choices m bs, x+t ∈ choices m cs := by
  rw [Occurrence.choices_append]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨x,hx,?_⟩
    rw [← add_assoc,FiberMass.vector_double,zero_add]
    exact hy
  · rintro ⟨x,hx,hy⟩
    exact ⟨x,hx,_,hy,by rw [← add_assoc,FiberMass.vector_double,zero_add]⟩

theorem prepareWith_exact (q : Instance) (removed : List Nat)
    (absorb : ∀ s ∈ choices q.1.length (MixedMatching.exceptional q),
      keepWord removed (s+ofList q.1.length q.1) ∈ choices q.1.length (MixedMatching.ordinary q) ↔
        s+ofList q.1.length q.1 ∈ choices q.1.length (MixedMatching.ordinary q)) :
    RePair.HasSum (prepareWith q removed) ↔ RePair.HasSum q := by
  let normal := MixedMatching.ordinary q
  let special := MixedMatching.exceptional q
  let t := ofList q.1.length q.1
  unfold RePair.HasSum
  change ofList (paint q.1.length removed q.1).length (paint q.1.length removed q.1) ∈
    choices (paint q.1.length removed q.1).length (paintBlocks q.1.length removed special ++ normal) ↔
    t ∈ choices q.1.length q.2
  rw [paint_length,paint_read,← CoordinateComponents.choices_perm (MixedMatching.partition_perm q),
    combined,combined]
  constructor
  · rintro ⟨part,hit,complete⟩
    obtain ⟨orig,ho,rfl⟩ := (choices_paint _ _ _ _).mp hit
    rw [← keep_add] at complete
    exact ⟨orig,ho,(absorb orig ho).mp complete⟩
  · rintro ⟨orig,ho,complete⟩
    refine ⟨keepWord removed orig,(choices_paint _ _ _ _).mpr ⟨orig,ho,rfl⟩,?_⟩
    rw [← keep_add]
    exact (absorb orig ho).mpr complete

theorem prepare_exact (q : Instance) : RePair.HasSum (prepare q) ↔ RePair.HasSum q :=
  prepareWith_exact q _ (fun s _ => ordinary_absorbs q (s+ofList q.1.length q.1))

end BooleanWitnessAlgebra.Conditional.Syndrome.MatchingAbsorb
