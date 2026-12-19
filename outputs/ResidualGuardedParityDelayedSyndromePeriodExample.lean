import ResidualGuardedParityDelayedSyndromeComponentExample

/-! A single connected star collapses, and a presentation by point alternatives can hide the periods. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods

open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineClauseLearning (pin)
open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual (vars)
open CanonicalResidual.Separator (component component_seed)

def starEq (j : Nat) : Eqn := ⟨[0,j+1],false⟩

def starRows (n : Nat) : Equations := (List.range n).map starEq

def star (n : Nat) : Body := (List.range (n+1)).map unit

private theorem star_valid (n : Nat) : Valid (star n) := by
  constructor
  · intro f hf F hF
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
    obtain rfl := List.mem_singleton.mp hF
    simp [Affine.scope]
  · apply List.pairwise_map.mpr
    apply (List.nodup_range (n := n+1)).imp
    intro x y diff v hx hy
    exact diff ((List.mem_singleton.mp hx).symm.trans (List.mem_singleton.mp hy))

private theorem star_holds (n : Nat) (a : Assignment) : Holds (star n) a := by
  intro f hf
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
  exact ⟨[],List.mem_cons_self,by simp [AffineSystem.Holds]⟩

private theorem indexed_row {n : Nat} {q : Eqn × Nat} (h : q ∈ (starRows n).zipIdx) :
    q.1 = starEq q.2 := by
  simpa only [starRows,Nat.sub_zero,List.getElem_map,List.getElem_range] using List.fst_eq_of_mem_zipIdx h

private theorem indexed_factor {n : Nat} {p : Factor × Nat} (h : p ∈ (star n).zipIdx) :
    p.1 = unit p.2 := by
  simpa only [star,Nat.sub_zero,List.getElem_map,List.getElem_range] using List.fst_eq_of_mem_zipIdx h

theorem star_connected (n : Nat) : (Blocks.componentList (starRows n) (star n)).length = 1 := by
  let H := Blocks.graph (starRows n) (star n)
  let cs := Blocks.componentList (starRows n) (star n)
  let center := component H ∅ 0
  have centerLive : 0 ∈ vars H := Blocks.graph_vertex
    (Blocks.graph_factor (List.mem_map_of_mem (List.mem_range.mpr (Nat.succ_pos n)) : unit 0 ∈ star n))
    List.mem_cons_self
  have centerListed : center ∈ cs := (Blocks.componentList_exact ..).mpr (Finset.mem_image.mpr ⟨0,centerLive,rfl⟩)
  have onlyCenter (S : Finset Nat) (hS : S ∈ cs) : S ∈ [center] := by
    obtain ⟨v,live,rfl⟩ := Finset.mem_image.mp ((Blocks.componentList_exact ..).mp hS)
    by_cases zero : v = 0
    · subst v
      exact List.mem_cons_self
    · have range : v < n+1 := by
        rcases List.mem_append.mp ((Blocks.graph_labels ..).mp live) with localName | mentioned
        · obtain ⟨f,hf,inside⟩ := mem_support.mp localName
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
          have eq : v = j := List.mem_singleton.mp inside
          exact eq.symm ▸ List.mem_range.mp hj
        · obtain ⟨e,he,inside⟩ := XORSAT.mem_labels.mp mentioned
          obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
          have bound := List.mem_range.mp hj
          simp only [starEq,List.mem_cons,List.not_mem_nil,or_false] at inside
          omega
      have earlier : v-1 < n := by omega
      have row : starEq (v-1) ∈ starRows n := List.mem_map_of_mem (List.mem_range.mpr earlier)
      have vIn : v ∈ (starEq (v-1)).vars := by simp [starEq,show v-1+1=v by omega]
      have block := (Blocks.componentList_exact ..).mp hS
      have touches := (Blocks.meets_exact ..).mpr ⟨v,vIn,component_seed H ∅ v⟩
      have zeroIn := Blocks.edge_within block (Blocks.graph_row row) touches 0 List.mem_cons_self
      have same := CanonicalResidual.Components.component_eq live centerLive zeroIn (component_seed H ∅ 0)
      exact List.mem_singleton.mpr same
  have unique : cs.Nodup := List.nodup_dedup _
  have upper : cs.length ≤ 1 := List.Nodup.length_le_of_subset unique onlyCenter
  exact Nat.le_antisymm upper (List.length_pos_of_mem centerListed)

private def residue (a : Assignment) (j : Nat) : Bool := a 0 + a (j+1)

private def sends (a : Assignment) (i j : Nat) : Bool := if i=j+1 then residue a j else 0

private def shifts (a : Assignment) (i _ : Nat) (v : Nat) : Bool :=
  if i=v ∧ i≠0 then residue a (i-1) else 0

private theorem star_contribution (n : Nat) (fs : Body) (size : fs.length = n+1)
    (a : Assignment) (j : Nat) (inRange : j < n) :
    shiftSum fs 0 j (sends a) = residue a j := by
  have unpack : (fs.zipIdx.map (fun p => sends a p.2 j)) =
      (List.range (n+1)).map (fun i => sends a i j) := by
    rw [show (fun p : Factor × Nat => sends a p.2 j) = (fun i => sends a i j) ∘ Prod.snd from rfl]
    rw [← List.map_map,List.zipIdx_map_snd]
    simp only [size,← List.range_eq_range']
  rw [shiftSum,unpack,← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range]
  rw [Finset.sum_eq_single (j+1)]
  · simp only [sends,ite_true]
  · intro i _ ne
    exact ite_eq_right ne
  · intro missing
    exact (missing (Finset.mem_range.mpr (Nat.succ_lt_succ inRange))).elim

private theorem star_saturation_with (n : Nat) (fs : Body) (size : fs.length = n+1)
    (scope : ∀ p ∈ fs.zipIdx, ∀ q ∈ (starRows n).zipIdx, restrict p.1.1 q.1 = restrict [p.2] q.1)
    (move : ∀ p ∈ fs.zipIdx, ∀ o ∈ p.1.2.zipIdx, ∀ d, homogeneous o.1 d)
    (a : Assignment) : (saturate (starRows n) fs).Holds a := by
  apply (saturate_models ..).mpr
  refine ⟨sends a,shifts a,?_,?_⟩
  · intro q hq
    have idx : q.2 < n := by simpa [starRows] using List.snd_lt_of_mem_zipIdx hq
    rw [indexed_row hq,star_contribution n fs size a _ idx]
    have base : linear (starEq q.2).vars a = residue a q.2 := by simp [linear,starEq,residue]
    rw [base]
    change residue a q.2 + residue a q.2 = false
    cases residue a q.2 <;> decide
  · intro p hp o ho
    refine ⟨move p hp o ho _,?_⟩
    intro q hq
    unfold value
    rw [scope p hp q hq,indexed_row hq]
    by_cases same : p.2 = q.2+1
    · simp [restrict,starEq,shifts,sends,same]
    · by_cases center : p.2 = 0
      · simp [center,restrict,starEq,shifts,sends]
      · have away : q.2+1 ≠ p.2 := Ne.symm same
        simp [same,away,Ne.symm center,restrict,starEq,sends]

theorem star_saturation (n : Nat) (a : Assignment) : (saturate (starRows n) (star n)).Holds a := by
  apply star_saturation_with n _ (by simp [star]) _ _ a
  · intro p hp q hq
    rw [indexed_factor hp]
    rfl
  · intro p hp o ho d
    have present := List.fst_mem_of_mem_zipIdx ho
    rw [indexed_factor hp] at present
    have one : o.1 = [] := List.mem_singleton.mp present
    simp [homogeneous,one]

private theorem compact_taut (G : Equations) (every : ∀ a, G.Holds a) : GuardBasis.compact G = [] := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    have known : AffineWidthTwo.implies ([],e) = true :=
      (AffineWidthTwo.implies_exact [] e).mpr (fun a _ => every a e List.mem_cons_self)
    have rest : ∀ a, AffineSystem.Holds G a := fun a r hr => every a r (List.mem_cons_of_mem _ hr)
    simpa only [GuardBasis.compact,List.foldl_cons,GuardBasis.insert,ite_eq_left known] using ih rest

private theorem zero_table (G : Equations) (fs : Body) (valid : Valid fs)
    (every : ∀ a, (saturate G (Parallels.simplify fs)).Holds a) : tableSize G fs ≤ 1 := by
  have nil : GuardBasis.compact (saturate G (Parallels.simplify fs)) = [] := compact_taut _ every
  have small := (checkRows_prior_length G fs).trans
    (checkRowsWithinAlternatives_saturated_length G (Parallels.simplify fs))
  rw [nil] at small
  have empty : (checkRows G fs).length = 0 := Nat.eq_zero_of_le_zero small
  have bound := tableSize_rows G fs valid
  rw [empty,pow_zero] at bound
  exact bound

theorem star_reduced_table (n : Nat) : tableSize (starRows n) (star n) ≤ 1 := by
  have unchanged : Parallels.simplify (star n) = star n := by
    have live : XORSAT.solve [] = true :=
      (XORSAT.solve_eq_true_iff []).mpr ⟨fun _ => false,by simp [AffineSystem.Holds]⟩
    simp only [Parallels.simplify,star,List.map_map]
    apply List.map_congr_left
    intro v _
    simp [Parallels.shorten,unit,live,Parallels.insertAlternative]
  exact zero_table _ _ (star_valid n) (fun a => by rw [unchanged]; exact star_saturation n a)

theorem star_original_table (n : Nat) :
    (table (starRows n) (star n ++ [free (starRows n) (star n)])).length = 2^n := by
  apply Nat.le_antisymm
  · simpa [starRows] using acceptsRows_table_bound (starRows n) (star n) (star_valid n)
  · rw [← words_length]
    apply List.Nodup.length_le_of_subset (words_nodup n)
    intro s seen
    have size := (words_exact ..).mp seen
    rw [completed_exact _ _ (star_valid n)]
    let a : Assignment := fun v => if v=0 then false else s[v-1]?.getD false
    refine ⟨a,star_holds n a,?_⟩
    apply List.ext_getElem
    · simp [starRows,size]
    · intro i left right
      have positive : i+1 ≠ 0 := by omega
      simp only [starRows,List.map_map,List.getElem_map,List.getElem_range,Function.comp_apply,starEq,
        List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,a,ite_true,
        ite_eq_right positive,Nat.add_sub_cancel,List.getElem?_eq_getElem right,
        Option.getD_some,← Bool.zero_eq_false,zero_add]

def splitUnit (v : Nat) : Factor := ([v],[[pin (v,false)],[pin (v,true)]])

def splitStar (n : Nat) : Body := (List.range (n+1)).map splitUnit

theorem splitUnit_full (v : Nat) (a : Assignment) : Local (splitUnit v) a := by
  refine ⟨[pin (v,a v)],?_,?_⟩
  · cases a v <;> simp [splitUnit]
  · exact (AffineClauseVolume.cons_holds (v,a v) a).mpr ⟨rfl,by simp [AffineSystem.Holds]⟩

theorem splitStar_full (n : Nat) (a : Assignment) : Holds (splitStar n) a := by
  intro f hf
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
  exact splitUnit_full v a

private theorem star_preserves_guard (n : Nat) (fs : Body)
    (scope : ∀ p ∈ fs.zipIdx, ∀ q ∈ (starRows n).zipIdx, restrict p.1.1 q.1 = restrict [p.2] q.1)
    (fixed : ∀ p ∈ fs.zipIdx, [pin (p.2,false)] ∈ p.1.2) (a : Assignment) :
    (saturate (starRows n) fs).Holds a → (starRows n).Holds a := by
  intro sat
  obtain ⟨s,d,main,all⟩ := (saturate_models ..).mp sat
  have no (p : Factor × Nat) (hp : p ∈ fs.zipIdx)
      (q : Eqn × Nat) (hq : q ∈ (starRows n).zipIdx) : s p.2 q.2 = 0 := by
    obtain ⟨i,hi,atChoice⟩ := List.mem_iff_getElem.mp (fixed p hp)
    have option : ([pin (p.2,false)],i) ∈ p.1.2.zipIdx :=
      List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hi,atChoice])
    obtain ⟨zero,test⟩ := all p hp _ option
    have pinned : d p.2 i p.2 = 0 := by
      have atV := zero (pin (p.2,false)) List.mem_cons_self
      simpa only [AffineClauseLearning.pin,linear,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using atV
    have total := test q hq
    have nil : value p.1.1 q.1 (d p.2 i) = 0 := by
      unfold value
      rw [scope p hp q hq]
      have allZero (w : Nat) (hw : w ∈ restrict [p.2] q.1) : d p.2 i w = 0 := by
        have eq : w = p.2 := List.mem_singleton.mp (List.contains_iff_mem.mp (List.mem_filter.mp hw).2)
        exact eq.symm ▸ pinned
      have shape := List.map_congr_left allZero
      rw [shape]
      simp
    exact (total.symm.trans nil)
  intro e he
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp he
  have q : (e,j) ∈ (starRows n).zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hj,eq])
  have contribution : shiftSum fs 0 j s = 0 := by
    unfold shiftSum
    rw [List.map_congr_left (fun p hp => no p hp _ q)]
    simp
  have guard := main _ q
  rw [contribution,add_zero] at guard
  exact guard

theorem splitStar_preserves_guard (n : Nat) (a : Assignment) :
    (saturate (starRows n) (splitStar n)).Holds a → (starRows n).Holds a := by
  have indexed (p : Factor × Nat) (hp : p ∈ (splitStar n).zipIdx) : p.1 = splitUnit p.2 := by
    simpa only [splitStar,Nat.sub_zero,List.getElem_map,List.getElem_range]
      using List.fst_eq_of_mem_zipIdx hp
  apply star_preserves_guard n (splitStar n) _ _ a
  · intro p hp q hq
    rw [indexed p hp]
    rfl
  · intro p hp
    rw [indexed p hp]
    exact List.mem_cons_self

private theorem splitStar_valid (n : Nat) : Valid (splitStar n) := by
  constructor
  · intro f hf F hF
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hf
    simp only [splitUnit,List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl <;> simp [Affine.scope,splitUnit,AffineClauseLearning.pin]
  · apply List.pairwise_map.mpr
    apply (List.nodup_range (n := n+1)).imp
    intro x y diff v hx hy
    exact diff ((List.mem_singleton.mp hx).symm.trans (List.mem_singleton.mp hy))

private def leafWord {n : Nat} (x : Fin n → Bool) : Assignment := fun v =>
  if writable : v-1 < n ∧ v ≠ 0 then x ⟨_,writable.1⟩ else 0

private theorem leafWord_root {n : Nat} (x : Fin n → Bool) : leafWord x 0 = 0 := by
  simp [leafWord]

private theorem leafWord_leaf {n : Nat} (x : Fin n → Bool) (i : Fin n) : leafWord x (i.val+1) = x i := by
  have writable : i.val + 1 - 1 < n ∧ i.val+1 ≠ 0 := ⟨by simp,by omega⟩
  simp only [leafWord,dite_eq_left writable]
  exact congrArg x (Fin.ext (Nat.add_sub_cancel i.val 1))

private theorem signature_injective {n : Nat} {H : Equations}
    (exactOn : ∀ a, H.Holds a ↔ (starRows n).Holds a) :
    Function.Injective (fun x : Fin n → Bool => H.map (fun e => linear e.vars (leafWord x))) := by
  intro x y same
  have constants : H.Holds (fun _ => 0) := by
    apply (exactOn _).mpr
    intro e he
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
    rfl
  let joined : Assignment := fun v => leafWord x v + leafWord y v
  have sat : H.Holds joined := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp he
    have agrees : linear H[j].vars (leafWord x) = linear H[j].vars (leafWord y) := by
      have entry := congrArg (fun ls : Bits => ls[j]?) same
      simpa only [List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.some.injEq] using entry
    have zero : linear H[j].vars (fun _ => 0) = 0 := by
      generalize H[j].vars = vs
      induction vs with
      | nil => rfl
      | cons v tail ih => exact (zero_add _).trans ih
    have rhs := (constants H[j] (List.getElem_mem hj))
    change linear H[j].vars (fun _ => 0) = H[j].rhs at rhs
    rw [zero] at rhs
    change linear H[j].vars (fun v => leafWord x v + leafWord y v) = _
    rw [linear_add,agrees,← rhs]
    cases linear H[j].vars (leafWord y) <;> decide
  funext i
  have hit := ((exactOn joined).mp sat) (starEq i.val) (List.mem_map_of_mem (List.mem_range.mpr i.isLt))
  have agree : x i + y i = false := by
    simpa only [starEq,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      add_zero,joined,leafWord_root,leafWord_leaf,zero_add] using hit
  have xor_zero (p q : Bool) : p+q = false ↔ p = q := by cases p <;> cases q <;> decide
  exact (xor_zero _ _).mp agree

private theorem star_prior_table (n : Nat) (fs : Body) (valid : Valid fs) (localFull : ∀ a, Holds fs a)
    (guard : ∀ a, (saturate (starRows n) fs).Holds a → (starRows n).Holds a) :
    let H := checkRowsWithinAlternatives (starRows n) fs
    (table H (fs ++ [free H fs])).length = 2^n := by
  let H := checkRowsWithinAlternatives (starRows n) fs
  let T := table H (fs ++ [free H fs])
  have sound (a : Assignment) : H.Holds a ↔ (starRows n).Holds a := by
    unfold H checkRowsWithinAlternatives
    dsimp only
    split
    · rw [GuardBasis.compact_exact]
      exact ⟨guard a,saturate_relaxes _ _ _⟩
    · exact GuardBasis.compact_exact _ _
  have sub : (Finset.univ.image (fun x : Fin n → Bool => H.map (fun e => linear e.vars (leafWord x)))) ⊆ T.toFinset := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hb
    exact List.mem_toFinset.mpr ((completed_exact H _ valid _).mpr ⟨leafWord x,localFull _,rfl⟩)
  have image : (Finset.univ.image (fun x : Fin n → Bool => H.map (fun e => linear e.vars (leafWord x)))).card = 2^n := by
    rw [Finset.card_image_of_injective _ (signature_injective sound)]
    simp
  have below : H.length ≤ n := by
    exact (checkRowsWithinAlternatives_length ..).trans ((GuardBasis.compact_length _).trans_eq (by simp [starRows]))
  change T.length = 2^n
  apply Nat.le_antisymm
  · exact (acceptsRows_table_bound H _ valid).trans
      (Nat.pow_le_pow_right (by decide) below)
  · exact (image.ge.trans (Finset.card_le_card sub)).trans (List.toFinset_card_le T)

theorem splitStar_old_table (n : Nat) :
    let H := checkRowsWithinAlternatives (starRows n) (splitStar n)
    (table H (splitStar n ++ [free H (splitStar n)])).length = 2^n :=
  star_prior_table n _ (splitStar_valid n) (splitStar_full n) (splitStar_preserves_guard n)

private theorem splitUnit_merge (v : Nat) :
    (Parallels.shorten (splitUnit v)).2 = [Parallels.join [pin (v,true)] [pin (v,false)]] := by
  let F : Equations := [pin (v,false)]
  let G : Equations := [pin (v,true)]
  have sat (b : Bool) : (XORSAT.solve [pin (v,b)]) = true := by
    apply (XORSAT.solve_eq_true_iff _).mpr
    exact ⟨fun _ => b,(AffineClauseVolume.cons_holds (v,b) _).mpr ⟨rfl,by simp [AffineSystem.Holds]⟩⟩
  have compatible : Parallels.canJoin G F = true :=
    Bool.and_eq_true_iff.mpr ⟨(Parallels.parallel_exact G F).mpr (fun _ => Iff.rfl),sat false⟩
  change ([F,G].filter XORSAT.solve).foldl (fun cur T => Parallels.insertAlternative T cur) [] =
    [Parallels.join G F]
  have fLive : XORSAT.solve F = true := sat false
  have gLive : XORSAT.solve G = true := sat true
  simp only [List.filter_cons,fLive,gLive,ite_true,List.filter_nil,List.foldl_cons,List.foldl_nil,
    Parallels.insertAlternative,compatible]

private theorem splitStar_saturation (n : Nat) (a : Assignment) :
    (saturate (starRows n) (Parallels.simplify (splitStar n))).Holds a := by
  have indexed (p : Factor × Nat) (hp : p ∈ (Parallels.simplify (splitStar n)).zipIdx) :
      p.1 = Parallels.shorten (splitUnit p.2) := by
    simpa only [Parallels.simplify,splitStar,Nat.sub_zero,List.getElem_map,List.getElem_range]
      using List.fst_eq_of_mem_zipIdx hp
  apply star_saturation_with n _ (by simp [Parallels.simplify,splitStar]) _ _ a
  · intro p hp q hq
    rw [indexed p hp]
    rfl
  · intro p hp o ho d
    have chosen := List.fst_mem_of_mem_zipIdx ho
    rw [indexed p hp] at chosen
    let F := Parallels.join [pin (p.2,true)] [pin (p.2,false)]
    have shape : (Parallels.shorten (splitUnit p.2)).2 = [F] := splitUnit_merge p.2
    have taken : o.1 = F := List.mem_singleton.mp (shape ▸ chosen)
    have all (b : Assignment) : F.Holds b := by
      obtain ⟨T,hT,sat⟩ := (Parallels.shorten_exact (splitUnit p.2) b).mpr (splitUnit_full p.2 b)
      obtain rfl := List.mem_singleton.mp (shape ▸ hT)
      exact sat
    have kernel := (Parallels.translated F (fun _ => 0) d (all _)).mp (all d)
    have unchanged : (fun v => d v + 0) = d := funext (fun _ => add_zero _)
    rw [unchanged] at kernel
    intro e he
    rw [taken] at he
    exact kernel (Parallels.zeroRow e) (List.mem_map_of_mem he)

theorem splitStar_reduced_table (n : Nat) : tableSize (starRows n) (splitStar n) ≤ 1 :=
  zero_table _ _ (splitStar_valid n) (splitStar_saturation n)

theorem splitStar_expanded_rows (n : Nat) :
    (expanded (starRows n) (Parallels.simplify (splitStar n))).length ≤ n+(n+1)*(1+n) := by
  let cost (v : Nat) := (Parallels.join [pin (v,true)] [pin (v,false)]).length+n
  have rows : (starRows n).length = n := by simp [starRows]
  rw [expanded_length,rows]
  have profile : ((Parallels.simplify (splitStar n)).map (fun f =>
      (f.2.map (fun F => F.length+n)).sum)) = (List.range (n+1)).map cost := by
    simp only [Parallels.simplify,splitStar,List.map_map]
    apply List.map_congr_left
    intro v _
    simp only [Function.comp_apply,splitUnit_merge,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,add_zero,cost]
  rw [profile]
  have bound (vs : List Nat) : (vs.map cost).sum ≤ vs.length*(1+n) := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      have head : cost v ≤ 1+n := Nat.add_le_add_right (Parallels.join_count _ _) n
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm (vs.length*(1+n))]
      exact Nat.add_le_add head ih
  exact Nat.add_le_add_left (by simpa only [List.length_range] using bound (List.range (n+1))) n

private def triangleRow (x y : Nat) : Eqn := ⟨[x,y],false⟩

def triangle (x y : Nat) : Factor := ([x,y],[[pin (x,false)],[pin (y,false)],[triangleRow x y]])

private theorem triangle_sum (x y : Nat) (a : Assignment) :
    AffineSystem.Holds [triangleRow x y] a ↔ a x+a y=false := by
  simp [triangleRow,AffineSystem.Holds,AffineEquation.Holds]

private theorem triangle_scoped (x y : Nat) : Scoped (triangle x y) := by
  intro S hS
  simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at hS
  rcases hS with rfl | rfl | rfl <;> simp [Affine.scope,triangle,triangleRow,AffineClauseLearning.pin]

private theorem triangle_full (x y : Nat) (a : Assignment) : Local (triangle x y) a := by
  by_cases zeroX : a x = false
  · exact ⟨_,List.mem_cons_self,(AffineClauseVolume.cons_holds ..).mpr ⟨zeroX,by simp [AffineSystem.Holds]⟩⟩
  by_cases zeroY : a y = false
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,
      (AffineClauseVolume.cons_holds ..).mpr ⟨zeroY,by simp [AffineSystem.Holds]⟩⟩
  have yesX : a x = true := Bool.eq_true_of_ne_false zeroX
  have yesY : a y = true := Bool.eq_true_of_ne_false zeroY
  exact ⟨_,by simp [triangle],(triangle_sum x y a).mpr (by rw [yesX,yesY]; decide)⟩

private theorem triangle_unchanged (x y : Nat) (diff : x ≠ y) :
    Parallels.shorten (triangle x y) = triangle x y := by
  let X : Equations := [pin (x,false)]
  let Y : Equations := [pin (y,false)]
  let Z : Equations := [triangleRow x y]
  let atX : Assignment := fun v => decide (v=x)
  let atY : Assignment := fun v => decide (v=y)
  have holdX (a : Assignment) : X.Holds a ↔ a x=false := by
    simp [X,AffineClauseVolume.pin_holds,AffineSystem.Holds]
  have holdY (a : Assignment) : Y.Holds a ↔ a y=false := by
    simp [Y,AffineClauseVolume.pin_holds,AffineSystem.Holds]
  have liveX : XORSAT.solve X = true := (XORSAT.solve_eq_true_iff ..).mpr ⟨_,(holdX (fun _ => false)).mpr rfl⟩
  have liveY : XORSAT.solve Y = true := (XORSAT.solve_eq_true_iff ..).mpr ⟨_,(holdY (fun _ => false)).mpr rfl⟩
  have liveZ : XORSAT.solve Z = true := (XORSAT.solve_eq_true_iff ..).mpr ⟨_,(triangle_sum x y (fun _ => false)).mpr rfl⟩
  have noYX : Parallels.parallel Y X = false := by
    apply Bool.eq_false_iff.mpr
    intro par
    have apart : Y.Holds atX ↔ X.Holds atX := (Parallels.parallel_exact ..).mp par atX
    rw [holdY,holdX] at apart
    simp [atX,Ne.symm diff] at apart
  have noZX : Parallels.parallel Z X = false := by
    apply Bool.eq_false_iff.mpr
    intro par
    have apart : Z.Holds atY ↔ X.Holds atY := (Parallels.parallel_exact ..).mp par atY
    rw [triangle_sum,holdX] at apart
    simp [atY,diff] at apart
  have noZY : Parallels.parallel Z Y = false := by
    apply Bool.eq_false_iff.mpr
    intro par
    have apart : Z.Holds atX ↔ Y.Holds atX := (Parallels.parallel_exact ..).mp par atX
    rw [triangle_sum,holdY] at apart
    simp [atX,Ne.symm diff] at apart
  change ([x,y],([X,Y,Z].filter XORSAT.solve).foldl (fun cur F => Parallels.insertAlternative F cur) []) =
    ([x,y],[X,Y,Z])
  simp only [List.filter_cons,liveX,liveY,liveZ,ite_true,List.filter_nil,List.foldl_cons,List.foldl_nil,
    Parallels.insertAlternative,Parallels.canJoin,noYX,noZX,noZY,Bool.false_and,Bool.false_eq_true,ite_false]

private theorem triangle_affordable (x y : Nat) : Quotient.affordable (triangle x y) = true := by
  have width : (Quotient.basis (triangle x y)).length ≤ 3 := GuardBasis.compact_length _
  exact (Quotient.affordable_iff _).mpr
    ((Nat.pow_le_pow_right (by decide) width).trans (show 2^3 ≤ 10 from by decide))

def triangleStar (n : Nat) : Body := (List.range (n+1)).map fun v => triangle v (n+1+v)

private theorem triangleStar_index (n : Nat) (p : Factor × Nat) (hp : p ∈ (triangleStar n).zipIdx) :
    p.1 = triangle p.2 (n+1+p.2) := by
  simpa only [triangleStar,Nat.sub_zero,List.getElem_map,List.getElem_range] using List.fst_eq_of_mem_zipIdx hp

private theorem triangleStar_valid (n : Nat) : Valid (triangleStar n) := by
  refine ⟨?_,?_⟩
  · intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact triangle_scoped i (n+1+i)
  · have disjoint (i j : Nat) (hi : i < n+1) (hj : j < n+1) (hne : i ≠ j) :
        Apart (triangle i (n+1+i)) (triangle j (n+1+j)) := by
      intro v hv hw
      simp only [triangle,List.mem_cons,List.not_mem_nil,or_false] at hv hw
      omega
    rw [triangleStar,List.pairwise_map]
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj earlier
    simp only [List.getElem_range]
    exact disjoint i j (by simpa only [List.length_range] using hi)
      (by simpa only [List.length_range] using hj) (Nat.ne_of_lt earlier)

private theorem triangleStar_same (n : Nat) : Parallels.simplify (triangleStar n) = triangleStar n := by
  simp only [Parallels.simplify,triangleStar,List.map_map]
  exact List.map_congr_left (fun i _ => triangle_unchanged _ _ (by omega))

private theorem triangle_restrict (n i : Nat) {q : Eqn × Nat} (hq : q ∈ (starRows n).zipIdx) :
    restrict (triangle i (n+1+i)).1 q.1 = restrict [i] q.1 := by
  have low : q.2 < n := by simpa [starRows] using List.snd_lt_of_mem_zipIdx hq
  rw [indexed_row hq]
  unfold restrict
  apply List.filter_congr
  intro v hv
  have vmax : v ≤ n := by simp only [starEq,List.mem_cons,List.not_mem_nil,or_false] at hv; omega
  have neq : v ≠ n+1+i := by omega
  simp [triangle,neq]

theorem triangleStar_prior_table (n : Nat) :
    let H := checkRowsWithinAlternatives (starRows n) (Parallels.simplify (triangleStar n))
    (table H (triangleStar n ++ [free H (triangleStar n)])).length = 2^n := by
  rw [triangleStar_same]
  refine star_prior_table n _ (triangleStar_valid n) ?_ ?_
  · intro a f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact triangle_full ..
  · intro a
    apply star_preserves_guard n (triangleStar n) _ _ a
    · intro p hp q hq
      rw [triangleStar_index n p hp]
      exact triangle_restrict n p.2 hq
    · intro p hp
      rw [triangleStar_index n p hp]
      exact List.mem_cons_self

private theorem triangleStar_quotient_saturation (n : Nat) (a : Assignment) :
    (saturate (starRows n) (Quotient.improveBody (triangleStar n))).Holds a := by
  have indexed (p : Factor × Nat) (hp : p ∈ (Quotient.improveBody (triangleStar n)).zipIdx) :
      p.1 = Quotient.exactCover (triangle p.2 (n+1+p.2)) := by
    have shape : p.1 = Quotient.improve (triangle p.2 (n+1+p.2)) := by
      simpa only [Quotient.improveBody,triangleStar,Nat.sub_zero,List.getElem_map,List.getElem_range]
        using List.fst_eq_of_mem_zipIdx hp
    rw [shape,Quotient.improve,ite_eq_left (triangle_affordable ..)]
  apply star_saturation_with n _ (by simp [Quotient.improveBody,triangleStar]) _ _ a
  · intro p hp q hq
    rw [indexed p hp]
    exact triangle_restrict n p.2 hq
  · intro p hp o ho d
    have listed := List.fst_mem_of_mem_zipIdx ho
    rw [indexed p hp] at listed
    exact Quotient.exactCover_homogeneous
      ((Quotient.period_iff (triangle_scoped p.2 (n+1+p.2)) d).mpr
        (fun b => ⟨fun _ => triangle_full ..,fun _ => triangle_full ..⟩)) listed

theorem triangleStar_quotient_table (n : Nat) : tableSize (starRows n) (triangleStar n) ≤ 1 := by
  have cap := (checkRows_quotient_length (starRows n) (triangleStar n)).trans
    (checkRowsWithinAlternatives_saturated_length (starRows n) _)
  rw [triangleStar_same,compact_taut _ (triangleStar_quotient_saturation n)] at cap
  have empty : (checkRows (starRows n) (triangleStar n)).length = 0 := Nat.eq_zero_of_le_zero cap
  have bound := tableSize_rows (starRows n) (triangleStar n) (triangleStar_valid n)
  rw [empty,pow_zero] at bound
  exact bound

private theorem sum_cost {α : Type} (xs : List α) (cost : α → Nat) (cap : Nat)
    (small : ∀ x ∈ xs, cost x ≤ cap) : (xs.map cost).sum ≤ xs.length*cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (xs.length*cap)]
    exact Nat.add_le_add (small x List.mem_cons_self) (ih fun y hy => small y (List.mem_cons_of_mem _ hy))

theorem triangleStar_quotient_expanded_rows (n : Nat) :
    (expanded (starRows n) (Quotient.improveBody (Parallels.simplify (triangleStar n)))).length ≤
      n+(n+1)*(8*(3+n)) := by
  let cost (f : Factor) := (f.2.map (fun F => F.length+n)).sum
  have rows : (starRows n).length = n := by simp [starRows]
  rw [triangleStar_same,expanded_length,rows]
  apply Nat.add_le_add_left
  change ((Quotient.improveBody (triangleStar n)).map cost).sum ≤ _
  have size : (Quotient.improveBody (triangleStar n)).length = n+1 := by
    simp [Quotient.improveBody,triangleStar]
  rw [← size]
  apply sum_cost
  intro f hf
  obtain ⟨g,used,rfl⟩ := List.mem_map.mp hf
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp used
  let base := triangle v (n+1+v)
  change cost (Quotient.improve base) ≤ _
  rw [Quotient.improve,ite_eq_left (triangle_affordable v (n+1+v))]
  have width : (Quotient.basis base).length ≤ 3 := GuardBasis.compact_length _
  have choices : (Quotient.exactCover base).2.length ≤ 8 := by
    simp only [Quotient.exactCover,List.length_map]
    exact (Quotient.points_length base).trans (Nat.pow_le_pow_right (by decide) width)
  exact (sum_cost _ _ _ (fun F hF => Nat.add_le_add_right ((Quotient.exactCover_width base hF).trans width) n)).trans
    (Nat.mul_le_mul_right _ choices)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.star_connected
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.star_reduced_table
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.star_original_table
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.splitStar_preserves_guard
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.splitStar_old_table
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.splitStar_reduced_table
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.splitStar_expanded_rows
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.triangleStar_prior_table
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.triangleStar_quotient_table
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Periods.triangleStar_quotient_expanded_rows
