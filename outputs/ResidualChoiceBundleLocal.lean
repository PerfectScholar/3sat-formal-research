import ResidualChoiceBundleGroups

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection

open ConflictTransversal ConflictTransversal.ClassRelaxation

def markColor (a : Mark) : Color := a.2.2

def palette (ms : Targets OptionLabel) : List Color := (ms.map markColor).dedup

def colorsAt (ms : Targets OptionLabel) (r : Nat) : List Color :=
  ((ms.filter (fun a => a.1 == r)).map markColor).dedup

/-- Use the same ordering from the global palette for either local orientation. -/
def canonical (available : List Color) (a b : Color) : Bundle :=
  available.filter (fun c => (c == a) || (c == b))

def crossed (available left right : List Color) : List Bundle :=
  left.flatMap (fun a => (right.filter (fun b => b != a)).map (canonical available a))

def doubles (ps : Plan) (g : Group) : List Bundle :=
  (ps.filter (fun e => owner e == g)).map (fun e => [key e])

def localBundles (ms : Targets OptionLabel) (ps : Plan) (all : List Color) (g : Group) : List Bundle :=
  (match g.2 with
  | none => (colorsAt ms g.1).map (fun a => [a])
  | some j => doubles ps g ++ crossed all (colorsAt ms g.1) (colorsAt ms j)).dedup

def bundles (q : Input) (g : Group) : List Bundle :=
  localBundles (marked q) (pool q) (palette (marked q)) g

def family (q : Input) : List (Group × List Bundle) := (groups q).map (fun g => (g,bundles q g))

def Realizes (q : Input) (g : Group) (cs : Bundle) (pick : Nat → Mark) : Prop :=
  (∀ r ∈ rows g, (pick r).1 = r ∧ pick r ∈ marked q) ∧
  (∀ r ∈ rows g, ∀ s ∈ rows g, r ≠ s → ¬ Adjacent q.1.2 (pick r).2.1 (pick s).2.1) ∧
  ∀ c, c ∈ cs ↔ ∃ r ∈ rows g, (pick r).2.2 = c

theorem canonical_symm (all : List Color) (a b : Color) :
    canonical all a b = canonical all b a := by
  apply List.filter_congr
  intro c _
  rw [Bool.or_comm]

private theorem color_exact {ms : Targets OptionLabel} {r : Nat} {c : Color} :
    c ∈ colorsAt ms r ↔ ∃ a ∈ ms, a.1 = r ∧ a.2.2 = c := by
  simp only [colorsAt,List.mem_dedup,List.mem_map,List.mem_filter,beq_iff_eq,markColor]
  tauto

private theorem in_palette {ms : Targets OptionLabel} {a : Mark} (yes : a ∈ ms) :
    a.2.2 ∈ palette ms := List.mem_dedup.mpr (List.mem_map_of_mem yes)

private theorem canonical_exact {all : List Color} {a b : Color} (ha : a ∈ all) (hb : b ∈ all) (c : Color) :
    c ∈ canonical all a b ↔ c = a ∨ c = b := by
  simp only [canonical,List.mem_filter,Bool.or_eq_true,beq_iff_eq]
  constructor
  · exact And.right
  · rintro (rfl | rfl)
    · exact ⟨ha,Or.inl rfl⟩
    · exact ⟨hb,Or.inr rfl⟩

private theorem double_exact {ps : Plan} {g : Group} {cs : Bundle} :
    cs ∈ doubles ps g ↔ ∃ e ∈ ps, owner e = g ∧ cs = [key e] := by
  simp only [doubles,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨e,⟨seen,owns⟩,same⟩
    exact ⟨e,seen,owns,same.symm⟩
  · rintro ⟨e,seen,owns,same⟩
    exact ⟨e,⟨seen,owns⟩,same.symm⟩

private theorem cross_exact {all left right : List Color} {cs : Bundle} :
    cs ∈ crossed all left right ↔ ∃ a ∈ left, ∃ b ∈ right, b ≠ a ∧ cs = canonical all a b := by
  simp only [crossed,List.mem_flatMap,List.mem_map,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨a,ha,b,⟨hb,ne⟩,same⟩
    exact ⟨a,ha,b,hb,ne,same.symm⟩
  · rintro ⟨a,ha,b,hb,ne,same⟩
    exact ⟨a,ha,b,⟨hb,ne⟩,same.symm⟩

private theorem for_single {q : Input} {i : Nat} {a : Mark} (selected : a ∈ marked q)
    (atRow : a.1 = i) : Realizes q (i,none) [a.2.2] (fun _ => a) := by
  simp [Realizes,rows,selected,atRow,eq_comm]

private theorem for_pair {q : Input} {i j : Nat} {a b : Mark} {cs : Bundle}
    (different : i ≠ j) (chosenA : a ∈ marked q) (chosenB : b ∈ marked q)
    (first : a.1 = i) (second : b.1 = j) (legal : ¬ Adjacent q.1.2 a.2.1 b.2.1)
    (used : ∀ c, c ∈ cs ↔ c = a.2.2 ∨ c = b.2.2) :
    Realizes q (i,some j) cs (fun r => if r = i then a else b) := by
  have scope : rows (i,some j) = [i,j] := rfl
  refine ⟨?_,?_,?_⟩
  · intro r seen
    rw [scope] at seen
    rcases List.mem_cons.mp seen with rfl | tail
    · simp [first,chosenA]
    · obtain rfl := List.mem_singleton.mp tail
      simp [Ne.symm different,second,chosenB]
  · intro r seen s found ne
    rw [scope] at seen found
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen found
    rcases seen with rfl | rfl <;> rcases found with rfl | rfl
    · exact (ne rfl).elim
    · simpa [Ne.symm different] using legal
    · have flip : ¬ Adjacent q.1.2 b.2.1 a.2.1 := fun edge => legal (Or.symm edge)
      simpa [Ne.symm different] using flip
    · exact (ne rfl).elim
  · intro c
    rw [used c,scope]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨i,List.mem_cons_self,by simp⟩
      · exact ⟨j,by simp,by simp [Ne.symm different]⟩
    · rintro ⟨r,seen,color⟩
      rcases List.mem_cons.mp seen with rfl | tail
      · exact Or.inl (by simpa using color.symm)
      · obtain rfl := List.mem_singleton.mp tail
        exact Or.inr (by simpa [Ne.symm different] using color.symm)

theorem bundles_sound {q : Input} (shape : Shape q) {g : Group} (inGroups : g ∈ groups q)
    {cs : Bundle} (selected : cs ∈ bundles q g) : ∃ pick, Realizes q g cs pick := by
  rcases g with ⟨i,_ | j⟩
  · change cs ∈ ((colorsAt (marked q) i).map (fun a => [a])).dedup at selected
    obtain ⟨c,seen,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp selected)
    obtain ⟨a,used,row,same⟩ := color_exact.mp seen
    exact ⟨_,same ▸ for_single used row⟩
  · change cs ∈ (doubles (pool q) (i,some j) ++
      crossed (palette (marked q)) (colorsAt (marked q) i) (colorsAt (marked q) j)).dedup at selected
    have different := Nat.ne_of_lt (pair_group_order inGroups)
    rcases List.mem_append.mp (List.mem_dedup.mp selected) with paired | two
    · obtain ⟨e,used,atGroup,rfl⟩ := double_exact.mp paired
      have info := pool_exact.mp used
      have first : e.1.1 = i := congrArg Prod.fst atGroup
      have second : e.2.1 = j := Option.some.inj (congrArg Prod.snd atGroup)
      exact ⟨_,for_pair different info.1 info.2.1 first second info.2.2.2.2 (fun c => by
        change c ∈ [e.1.2.2] ↔ c = e.1.2.2 ∨ c = e.2.2.2
        simp [← info.2.2.2.1])⟩
    · obtain ⟨ca,seenA,cb,seenB,ne,rfl⟩ := cross_exact.mp two
      obtain ⟨a,usedA,rowA,sameA⟩ := color_exact.mp seenA
      obtain ⟨b,usedB,rowB,sameB⟩ := color_exact.mp seenB
      obtain ⟨_,offerA⟩ := (marked_exact shape a).mp usedA
      obtain ⟨_,offerB⟩ := (marked_exact shape b).mp usedB
      have legal : ¬ Adjacent q.1.2 a.2.1 b.2.1 := by
        intro edge
        exact ne ((sameB.symm.trans ((shape.within_class offerA.2.1 offerB.2.1 edge).symm)).trans sameA)
      have allA : ca ∈ palette (marked q) := sameA ▸ in_palette usedA
      have allB : cb ∈ palette (marked q) := sameB ▸ in_palette usedB
      exact ⟨_,for_pair different usedA usedB rowA rowB legal (fun c => by
        simpa only [sameA,sameB] using canonical_exact allA allB c)⟩

theorem bundles_complete {q : Input} {g : Group} (inGroups : g ∈ groups q)
    (pick : Nat → Mark) (all : ∀ r ∈ rows g, (pick r).1 = r ∧ pick r ∈ marked q)
    (compatible : ∀ r ∈ rows g, ∀ s ∈ rows g, r ≠ s → ¬ Adjacent q.1.2 (pick r).2.1 (pick s).2.1) :
    ∃ cs ∈ bundles q g, Realizes q g cs pick := by
  rcases g with ⟨i,_ | j⟩
  · have yes : i ∈ rows (i,none) := by simp [rows]
    obtain ⟨root,offered⟩ := all i yes
    refine ⟨[(pick i).2.2],?_,all,compatible,?_⟩
    · exact List.mem_dedup.mpr (List.mem_map_of_mem (color_exact.mpr ⟨_,offered,root,rfl⟩))
    · intro c
      simp [rows,eq_comm]
  · have order := pair_group_order inGroups
    have first : i ∈ rows (i,some j) := by simp [rows]
    have second : j ∈ rows (i,some j) := by simp [rows]
    let a := pick i
    let b := pick j
    have ea : a.1 = i ∧ a ∈ marked q := all i first
    have eb : b.1 = j ∧ b ∈ marked q := all j second
    have valid : ¬ Adjacent q.1.2 a.2.1 b.2.1 :=
      compatible i first j second (Nat.ne_of_lt order)
    have colorRows (cs : Bundle) (tags : ∀ c, c ∈ cs ↔ c = a.2.2 ∨ c = b.2.2) :
        Realizes q (i,some j) cs pick := by
      refine ⟨all,compatible,fun c => ?_⟩
      rw [tags c]
      change _ ↔ ∃ r ∈ [i,j], (pick r).2.2 = c
      constructor
      · rintro (rfl | rfl)
        · exact ⟨i,List.mem_cons_self,rfl⟩
        · exact ⟨j,by simp,rfl⟩
      · rintro ⟨r,seen,color⟩
        rcases List.mem_cons.mp seen with rfl | tail
        · exact Or.inl color.symm
        · obtain rfl := List.mem_singleton.mp tail
          exact Or.inr color.symm
    by_cases same : a.2.2 = b.2.2
    · have ordered : a.1 < b.1 := by simpa only [ea.1,eb.1] using order
      have seen := pool_exact.mpr ⟨ea.2,eb.2,ordered,same,valid⟩
      have owns : owner (a,b) = (i,some j) := by simp [owner,ea.1,eb.1]
      use [a.2.2]
      exact ⟨List.mem_dedup.mpr (List.mem_append_left _ (double_exact.mpr ⟨(a,b),seen,owns,rfl⟩)),
        colorRows _ (fun c => by simp [← same])⟩
    · have tagA : a.2.2 ∈ colorsAt (marked q) i := color_exact.mpr ⟨a,ea.2,ea.1,rfl⟩
      have tagB : b.2.2 ∈ colorsAt (marked q) j := color_exact.mpr ⟨b,eb.2,eb.1,rfl⟩
      use canonical (palette (marked q)) a.2.2 b.2.2
      exact ⟨List.mem_dedup.mpr (List.mem_append_right _
        (cross_exact.mpr ⟨_,tagA,_,tagB,Ne.symm same,rfl⟩)),
        colorRows _ (canonical_exact (in_palette ea.2) (in_palette eb.2))⟩


theorem bundles_small {q : Input} {g : Group} {cs : Bundle} (listed : cs ∈ bundles q g) :
    cs.Nodup ∧ (cs.length = 1 ∨ cs.length = 2) := by
  rcases g with ⟨i,_ | j⟩
  · change cs ∈ ((colorsAt (marked q) i).map (fun a => [a])).dedup at listed
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp listed)
    simp
  · change cs ∈ (doubles (pool q) (i,some j) ++
      crossed (palette (marked q)) (colorsAt (marked q) i) (colorsAt (marked q) j)).dedup at listed
    rcases List.mem_append.mp (List.mem_dedup.mp listed) with single | pair
    · obtain ⟨e,_,_,rfl⟩ := double_exact.mp single
      simp
    · obtain ⟨a,ha,b,hb,ne,rfl⟩ := cross_exact.mp pair
      have pa : a ∈ palette (marked q) := by
        obtain ⟨t,usingT,_,tag⟩ := color_exact.mp ha
        exact tag ▸ in_palette usingT
      have pb : b ∈ palette (marked q) := by
        obtain ⟨t,usingT,_,tag⟩ := color_exact.mp hb
        exact tag ▸ in_palette usingT
      have nodup : (canonical (palette (marked q)) a b).Nodup :=
        List.filter_sublist.nodup (List.nodup_dedup _)
      have keyset : (canonical (palette (marked q)) a b).toFinset = {a,b} := by
        ext c
        simp only [List.mem_toFinset,Finset.mem_insert,Finset.mem_singleton]
        exact canonical_exact pa pb c
      refine ⟨nodup,Or.inr ?_⟩
      rw [← List.toFinset_card_of_nodup nodup,keyset]
      exact Finset.card_pair (Ne.symm ne)
end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection
