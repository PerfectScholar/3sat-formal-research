import ResidualFourChoiceRecodingSplit

/-! Batch identification of four-choice blocks linked by permutation tables. -/
namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport

private def swap (x : Choice) : Choice := (x.2,x.1)
private def shift (v x : Choice) : Choice := (v.1 ^^ x.1,v.2 ^^ x.2)

private def basis (p : Mode) : Choice ≃ Choice where
  toFun := encode p
  invFun := decode p
  left_inv := decode_encode p
  right_inv := encode_decode p

private def exchange (b : Bool) : Choice ≃ Choice where
  toFun := if b then swap else id
  invFun := if b then swap else id
  left_inv := by intro x; cases b <;> rfl
  right_inv := by intro x; cases b <;> rfl

private def translated (v : Choice) : Choice ≃ Choice where
  toFun := shift v
  invFun := shift v
  left_inv := by
    rintro ⟨a,b⟩
    rcases v with ⟨u,w⟩
    cases a <;> cases b <;> cases u <;> cases w <;> rfl
  right_inv := by
    rintro ⟨a,b⟩
    rcases v with ⟨u,w⟩
    cases a <;> cases b <;> cases u <;> cases w <;> rfl

def affinePermutation (p : Mode) (b : Bool) (v : Choice) : Choice ≃ Choice :=
  ((basis p).trans (exchange b)).trans (translated v)

def permutations : List (Choice ≃ Choice) :=
  (List.finRange 3).flatMap fun p => [false,true].flatMap fun b =>
    choices.map (affinePermutation p b)

theorem permutations_count : permutations.length = 24 := by decide +kernel

private def tableOf (a b c d x : Choice) : Choice :=
  if x.1 then (if x.2 then d else c) else (if x.2 then b else a)

private theorem permutation_table : ∀ a b c d : Choice,
    (∀ x y : Choice, tableOf a b c d x = tableOf a b c d y → x = y) →
      ∃ (p : Mode) (s : Bool) (v : Choice), ∀ x : Choice,
        affinePermutation p s v x = tableOf a b c d x := by decide +kernel

theorem permutations_complete (e : Choice ≃ Choice) :
    ∃ f ∈ permutations, ∀ x, f x = e x := by
  have eq (x : Choice) : tableOf (e (false,false)) (e (false,true)) (e (true,false)) (e (true,true)) x = e x := by
    rcases x with ⟨a,b⟩
    cases a <;> cases b <;> rfl
  obtain ⟨p,b,v,same⟩ := permutation_table (e (false,false)) (e (false,true)) (e (true,false)) (e (true,true))
    (fun x y h => e.injective (by simpa only [eq] using h))
  exact ⟨affinePermutation p b v,List.mem_flatMap.mpr ⟨p,List.mem_finRange p,
    List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_map.mpr ⟨v,mem_choices v,rfl⟩⟩⟩,
    fun x => (same x).trans (eq x)⟩

private theorem affine_fixed_bound : ∀ (p : Mode) (b : Bool) (v : Choice),
    (∃ x : Choice, affinePermutation p b v x ≠ x) →
      (choices.filter fun x => affinePermutation p b v x == x).length ≤ 2 := by decide +kernel

theorem fixed_support_bound (e : Choice ≃ Choice) (nontrivial : ∃ x, e x ≠ x) :
    (choices.filter fun x => e x == x).length ≤ 2 := by
  obtain ⟨f,seen,eq⟩ := permutations_complete e
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp seen
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp hp
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
  simpa only [eq] using affine_fixed_bound p b v (by simpa only [eq] using nontrivial)

def graphOf (e : Choice ≃ Choice) (a b : Choice) : Bool := b == e a

def agreesWith (R : Choice → Choice → Bool) (e : Choice ≃ Choice) : Bool :=
  choicePairs.all fun p => R p.1 p.2 == graphOf e p.1 p.2

theorem matches_exact (R : Choice → Choice → Bool) (e : Choice ≃ Choice) :
    agreesWith R e = true ↔ ∀ a b, R a b = true ↔ b = e a := by
  constructor
  · intro yes a b
    have eq := beq_iff_eq.mp (List.all_eq_true.mp yes (a,b) (mem_choicePairs (a,b)))
    rw [eq]
    exact beq_iff_eq
  · intro correct
    apply List.all_eq_true.mpr
    rintro ⟨a,b⟩ _
    exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr ((correct a b).trans (beq_iff_eq (a := b) (b := e a)).symm))

def findPermutation (R : Choice → Choice → Bool) : Option (Choice ≃ Choice) :=
  let stored := choicePairs.map (fun p => (p,R p.1 p.2))
  permutations.find? (fun e => stored.all (fun (p,value) => value == graphOf e p.1 p.2))

theorem findPermutation_as_search (R : Choice → Choice → Bool) :
    findPermutation R = permutations.find? (agreesWith R) := by
  simp only [findPermutation,List.all_map,Function.comp_def]
  rfl

theorem stored_pair_count : choicePairs.length = 16 := by decide +kernel

theorem findPermutation_sound {R : Choice → Choice → Bool} {e : Choice ≃ Choice}
    (hit : findPermutation R = some e) : ∀ a b, R a b = true ↔ b = e a := by
  rw [findPermutation_as_search] at hit
  exact (matches_exact _ _).mp (List.find?_some hit)

theorem findPermutation_complete {R : Choice → Choice → Bool} {e : Choice ≃ Choice}
    (graph : ∀ a b, R a b = true ↔ b = e a) : ∃ f, findPermutation R = some f := by
  obtain ⟨f,mem,eq⟩ := permutations_complete e
  have hit : agreesWith R f = true := (matches_exact _ _).mpr (by simpa only [eq] using graph)
  cases found : findPermutation R with
  | none =>
      rw [findPermutation_as_search] at found
      have no := List.find?_eq_none.mp found f mem
      simp [hit] at no
  | some g => exact ⟨g,rfl⟩

structure Permutation where
  array : Vector Choice 4
  inverse : Vector Choice 4
  right : ∀ x, inverse.get (choiceIndex (array.get (choiceIndex x))) = x
  left : ∀ x, array.get (choiceIndex (inverse.get (choiceIndex x))) = x

def evaluate (p : Permutation) (x : Choice) : Choice := p.array.get (choiceIndex x)

def equiv (p : Permutation) : Choice ≃ Choice where
  toFun := evaluate p
  invFun := fun x => p.inverse.get (choiceIndex x)
  left_inv := p.right
  right_inv := p.left

@[local simp] private theorem get_vector {A : Type} {n : Nat} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'(i.isLt) = f i
  rw [Vector.getElem_ofFn]

def materialize (e : Choice ≃ Choice) : Permutation where
  array := Vector.ofFn (e ∘ fromIndex)
  inverse := Vector.ofFn (e.symm ∘ fromIndex)
  right := by simp [Function.comp_def,fromIndex_inverse]
  left := by simp [Function.comp_def,fromIndex_inverse]

@[simp] theorem evaluate_materialize (e : Choice ≃ Choice) (x : Choice) :
    evaluate (materialize e) x = e x := by simp [evaluate,materialize,Function.comp_def,fromIndex_inverse]

abbrev Layout (n : Nat) := Vector (Fin n × Permutation) n

def root {n : Nat} (q : Layout n) (i : Fin n) : Fin n := (q.get i).1

def move {n : Nat} (q : Layout n) (i : Fin n) : Choice ≃ Choice := equiv (q.get i).2

def lift {n : Nat} (q : Layout n) (a : Fin n → Choice) (i : Fin n) : Choice :=
  move q i (a (root q i))

def start (n : Nat) : Layout n := Vector.ofFn fun i => (i,materialize (Equiv.refl Choice))

theorem lift_start {n : Nat} (a : Fin n → Choice) : lift (start n) a = a := by
  funext i
  simp [lift,move,root,start,equiv]

def merge {n : Nat} (q : Layout n) (i j : Fin n) (e : Choice ≃ Choice) : Layout n :=
  let u := root q i
  let v := root q j
  if u = v then q else
    let bridge := ((move q i).trans e).trans (move q j).symm
    Vector.ofFn fun k => if root q k = v then (u,materialize (bridge.trans (move q k))) else q.get k

theorem merge_exact_lift {n : Nat} (q : Layout n) (a : Fin n → Choice)
    (i j : Fin n) (e : Choice ≃ Choice) (forced : lift q a j = e (lift q a i)) :
    lift (merge q i j e) a = lift q a := by
  by_cases same : root q i = root q j
  · simp [merge,same]
  · have transport : ((move q i).trans e).trans (move q j).symm (a (root q i)) = a (root q j) := by
      change (move q j).symm (e (lift q a i)) = a (root q j)
      rw [← forced]
      exact (move q j).symm_apply_apply _
    funext k
    have transfer (b : Fin n) : evaluate (materialize
        ((((move q i).trans e).trans (move q j).symm).trans (move q b))) (a (root q i)) =
        move q b (a (root q j)) := by
      rw [evaluate_materialize,Equiv.trans_apply,transport]
    by_cases inJ : root q k = root q j
    · have record : (merge q i j e).get k =
          (root q i,materialize ((((move q i).trans e).trans (move q j).symm).trans (move q k))) := by
        simp [merge,same,inJ]
      change evaluate ((merge q i j e).get k).2 (a ((merge q i j e).get k).1) = move q k (a (root q k))
      rw [record,inJ]
      exact transfer k
    · have record : (merge q i j e).get k = q.get k := by simp [merge,same,inJ]
      change evaluate ((merge q i j e).get k).2 (a ((merge q i j e).get k).1) = evaluate (q.get k).2 (a (q.get k).1)
      rw [record]

def scanEdge {n : Nat} (edges : Edges n) (q : Layout n) (ij : Fin n × Fin n) : Layout n :=
  (findPermutation (edges ij.1 ij.2)).elim q (merge q ij.1 ij.2)

def edgePositions (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i,j)

def discover {n : Nat} (edges : Edges n) : Layout n :=
  (edgePositions n).foldl (scanEdge edges) (start n)

theorem scanEdge_keeps {n : Nat} {edges : Edges n} (q : Layout n) (ij : Fin n × Fin n)
    {a : Fin n → Choice} (valid : original edges (lift q a)) :
    lift (scanEdge edges q ij) a = lift q a := by
  unfold scanEdge
  cases hit : findPermutation (edges ij.1 ij.2) with
  | none => rfl
  | some e =>
      change lift (merge q ij.1 ij.2 e) a = lift q a
      exact merge_exact_lift q a ij.1 ij.2 e ((findPermutation_sound hit _ _).mp (valid ij.1 ij.2))

theorem discover_keeps {n : Nat} {edges : Edges n} {a : Fin n → Choice}
    (valid : original edges a) : lift (discover edges) a = a := by
  have run (xs : List (Fin n × Fin n)) (q : Layout n) (fits : lift q a = a) :
      lift (xs.foldl (scanEdge edges) q) a = a := by
    induction xs generalizing q with
    | nil => exact fits
    | cons ij xs ih =>
        exact ih _ ((scanEdge_keeps q ij (fits.symm ▸ valid)).trans fits)
  exact run _ _ (lift_start a)

theorem edgePositions_count (n : Nat) : (edgePositions n).length = n*n := by
  simp [edgePositions,List.length_flatMap,List.map_const',List.sum_replicate]

def liveRoots {n : Nat} (q : Layout n) : Finset (Fin n) :=
  ((List.finRange n).map (root q)).toFinset

theorem liveRoots_mem {n : Nat} (q : Layout n) (r : Fin n) :
    r ∈ liveRoots q ↔ ∃ k, root q k = r := by simp [liveRoots,List.mem_map]

theorem merge_root {n : Nat} (q : Layout n) (i j k : Fin n) (e : Choice ≃ Choice)
    (different : root q i ≠ root q j) :
    root (merge q i j e) k = if root q k = root q j then root q i else root q k := by
  by_cases atJ : root q k = root q j
  · unfold root at *
    simp [merge,root,different,atJ]
  · unfold root at *
    simp [merge,root,different,atJ]

theorem merge_roots {n : Nat} (q : Layout n) (i j : Fin n) (e : Choice ≃ Choice)
    (different : root q i ≠ root q j) :
    liveRoots (merge q i j e) = (liveRoots q).erase (root q j) := by
  ext r
  rw [Finset.mem_erase]
  constructor
  · intro kept
    obtain ⟨k,eq⟩ := (liveRoots_mem _ _).mp kept
    rw [merge_root q i j k e different] at eq
    by_cases atJ : root q k = root q j
    · simp only [ite_eq_left atJ] at eq
      exact ⟨fun h => different (eq.trans h),(liveRoots_mem q r).mpr ⟨i,eq⟩⟩
    · simp only [ite_eq_right atJ] at eq
      exact ⟨fun h => atJ (eq.trans h),(liveRoots_mem q r).mpr ⟨k,eq⟩⟩
  · rintro ⟨differentJ,old⟩
    obtain ⟨k,eq⟩ := (liveRoots_mem q r).mp old
    exact (liveRoots_mem _ _).mpr ⟨k,by
      rw [merge_root q i j k e different,ite_eq_right (fun same => differentJ (eq.symm.trans same))]
      exact eq⟩

theorem merge_roots_decrease {n : Nat} (q : Layout n) (i j : Fin n) (e : Choice ≃ Choice)
    (different : root q i ≠ root q j) :
    (liveRoots (merge q i j e)).card + 1 = (liveRoots q).card := by
  rw [merge_roots q i j e different]
  exact Finset.card_erase_add_one ((liveRoots_mem _ _).mpr ⟨j,rfl⟩)

theorem merge_preserves_equal {n : Nat} (q : Layout n) (i j x y : Fin n) (e : Choice ≃ Choice)
    (same : root q x = root q y) : root (merge q i j e) x = root (merge q i j e) y := by
  by_cases connected : root q i = root q j
  · simpa [merge,connected] using same
  · rw [merge_root q i j x e connected,merge_root q i j y e connected,same]

theorem scan_preserves_equal {n : Nat} (edges : Edges n) (q : Layout n)
    (ij : Fin n × Fin n) (x y : Fin n) (same : root q x = root q y) :
    root (scanEdge edges q ij) x = root (scanEdge edges q ij) y := by
  unfold scanEdge
  cases findPermutation (edges ij.1 ij.2) with
  | none => exact same
  | some e => exact merge_preserves_equal q ij.1 ij.2 x y e same

theorem scan_unifies {n : Nat} (edges : Edges n) (q : Layout n) (i j : Fin n)
    (e : Choice ≃ Choice) (hit : findPermutation (edges i j) = some e) :
    root (scanEdge edges q (i,j)) i = root (scanEdge edges q (i,j)) j := by
  have eq : scanEdge edges q (i,j) = merge q i j e := by simp [scanEdge,hit]
  rw [eq]
  by_cases same : root q i = root q j
  · simpa [merge,same] using same
  · rw [merge_root q i j i e same,merge_root q i j j e same,ite_eq_right same,ite_eq_left rfl]

theorem discover_unifies {n : Nat} {edges : Edges n} (i j : Fin n)
    {e : Choice ≃ Choice} (hit : findPermutation (edges i j) = some e) :
    root (discover edges) i = root (discover edges) j := by
  have settled (xs : List (Fin n × Fin n)) (q : Layout n) (same : root q i = root q j) :
      root (xs.foldl (scanEdge edges) q) i = root (xs.foldl (scanEdge edges) q) j := by
    induction xs generalizing q with
    | nil => exact same
    | cons ij xs ih => exact ih _ (scan_preserves_equal edges q ij i j same)
  have scanned (xs : List (Fin n × Fin n)) (q : Layout n) (seen : (i,j) ∈ xs) :
      root (xs.foldl (scanEdge edges) q) i = root (xs.foldl (scanEdge edges) q) j := by
    induction xs generalizing q with
    | nil => simp at seen
    | cons ij xs ih =>
        rcases List.mem_cons.mp seen with eq | tail
        · subst ij
          exact settled xs _ (scan_unifies edges q i j e hit)
        · exact ih _ tail
  exact scanned _ _ (List.mem_flatMap.mpr
    ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩)

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Transport

