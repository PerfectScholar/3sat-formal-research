import ResidualChoiceBundleComponentsNative
import ResidualLinearPacketSyndromeClosureNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.CoordinateComponents

open Cslib Cslib.BitString
namespace Cover
export CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection (Family Bundle encFamily)
export CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.Components
  (Cell components resources components_perm components_separated components_poly)
end Cover
open CanonicalResidual.ConflictTransversal.ClassRelaxation (Color)

set_option maxHeartbeats 1900000

def supportWord (w : Bits) : List Nat :=
  (w.zipIdx.filter (fun p => p.1)).map Prod.snd

def supportBlock (b : Options) : List Nat := b.flatMap supportWord

def support (bs : Blocks) : List Nat := bs.flatMap supportBlock

def tag (p : Options × Nat) : Cover.Cell :=
  ((p.2,none),[(supportBlock p.1).map Sum.inl])

def tagged (bs : Blocks) : Cover.Family := bs.zipIdx.map tag

def groups (bs : Blocks) : List Cover.Family := Cover.components (tagged bs)

def readBlock (bs : Blocks) (c : Cover.Cell) : Options := bs.getD c.1.1 []

def readGroup (bs : Blocks) (g : Cover.Family) : Blocks := g.map (readBlock bs)

def layout (bs : Blocks) : List Blocks := (groups bs).map (readGroup bs)

private theorem tag_read {bs : Blocks} {p : Options × Nat} (hp : p ∈ bs.zipIdx) :
    readBlock bs (tag p) = p.1 := by
  have code := List.mk_mem_zipIdx_iff_getElem?.mp hp
  simp [readBlock,tag,List.getD,code]

theorem layout_perm (bs : Blocks) : (layout bs).flatten.Perm bs := by
  have perm := (Cover.components_perm (tagged bs)).map (readBlock bs)
  have readTagged : (tagged bs).map (readBlock bs) = bs := by
    rw [← List.zipIdx_map_fst 0 bs]
    simp only [tagged,List.map_map]
    rw [List.zipIdx_map_fst]
    exact (List.map_congr_left (fun _ h => tag_read h)).trans (List.zipIdx_map_fst 0 bs)
  have flat (gs : List Cover.Family) : (gs.map (readGroup bs)).flatten =
      gs.flatten.map (readBlock bs) := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.map_cons,List.flatten_cons,List.map_append,readGroup,ih]
  simpa only [layout,groups,flat,readTagged] using perm

private theorem resource_read {bs : Blocks} {g : Cover.Family} (hg : g ∈ groups bs)
    {i : Nat} (hi : i ∈ support (readGroup bs g)) :
    Sum.inl i ∈ Cover.resources g := by
  obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp hi
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  have cat : c ∈ tagged bs := (Cover.components_perm (tagged bs)).mem_iff.mp
    (List.mem_flatten.mpr ⟨g,hg,hc⟩)
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp cat
  rw [tag_read hp] at used
  exact List.mem_flatMap.mpr ⟨tag p,hc,by
    change Sum.inl i ∈ ([(supportBlock p.1).map Sum.inl] : List Cover.Bundle).flatten
    simpa using (List.mem_map_of_mem used :
      (Sum.inl i : Color) ∈ (supportBlock p.1).map Sum.inl)⟩

theorem layout_separated (bs : Blocks) :
    (layout bs).Pairwise (fun a b => List.Disjoint (support a) (support b)) := by
  unfold layout
  have aux (gs : List Cover.Family) (inGroups : gs ⊆ groups bs)
      (separate : gs.Pairwise (fun a b => List.Disjoint (Cover.resources a) (Cover.resources b))) :
      (gs.map (readGroup bs)).Pairwise (fun a b => List.Disjoint (support a) (support b)) := by
    induction gs with
    | nil => exact .nil
    | cons g gs ih =>
      obtain ⟨apart,tail⟩ := List.pairwise_cons.mp separate
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih (fun _ h => inGroups (List.mem_cons_of_mem _ h)) tail⟩
      intro x hx
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hx
      apply List.disjoint_left.mpr
      intro i hi hj
      exact (List.disjoint_left.mp (apart h hh)) (resource_read (inGroups List.mem_cons_self) hi)
        (resource_read (inGroups (List.mem_cons_of_mem _ hh)) hj)
  exact aux _ (fun _ h => h) (Cover.components_separated _)

def mask (w : Bits) (xs : List Nat) : Bits :=
  w.zipIdx.map (fun p => p.1 && xs.contains p.2)

private def restrict {m : Nat} (xs : List Nat) (w : Word m) : Word m :=
  fun i => if i.val ∈ xs then w i else false

theorem mask_length (w : Bits) (xs : List Nat) : (mask w xs).length = w.length := by
  simp [mask]

private theorem mask_read (w : Bits) (xs : List Nat) :
    ofList w.length (mask w xs) = restrict xs (ofList w.length w) := by
  funext i
  have sized : i.val < (mask w xs).length := by simpa only [mask_length] using i.isLt
  rw [restrict,ofList,List.getD_eq_getElem _ _ sized]
  have item : (mask w xs)[i.val] = (w[i.val] && xs.contains i.val) := by
    simp [mask,List.getElem_zipIdx]
  rw [item,ofList,List.getD_eq_getElem _ _ i.isLt]
  by_cases h : i.val ∈ xs
  · simp [h]
  · simp [h]

private theorem coordinate_in_support {m : Nat} {w : Bits} {i : Fin m}
    (h : ofList m w i = true) : i.val ∈ supportWord w := by
  have inside : i.val < w.length := by
    by_contra excludes
    simp [ofList,excludes] at h
  have val : w[i.val] = true := by simpa only [ofList,List.getD_eq_getElem _ _ inside] using h
  apply List.mem_map.mpr
  refine ⟨(true,i.val),List.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
  have z : (w.zipIdx)[i.val]'(by simpa using inside) = (true,i.val) := by
    simp [List.getElem_zipIdx,val]
  rw [← z]
  exact List.getElem_mem _

private theorem choices_supported {m : Nat} {bs : Blocks} {w : Word m}
    (used : w ∈ choices m bs) (i : Fin m) (outside : i.val ∉ support bs) : w i = false := by
  induction bs generalizing w with
  | nil =>
    have zero : w = 0 := used
    rw [zero]
    rfl
  | cons b bs ih =>
    obtain ⟨y,hy,z,hz,rfl⟩ := used
    have noY : i.val ∉ supportWord y := fun present => outside (List.mem_flatMap.mpr
      ⟨b,List.mem_cons_self,List.mem_flatMap.mpr ⟨y,hy,present⟩⟩)
    have noZ : i.val ∉ support bs := fun present => outside
      (List.mem_flatMap.mpr (by
        obtain ⟨s,hs,pos⟩ := List.mem_flatMap.mp present
        exact ⟨s,List.mem_cons_of_mem _ hs,pos⟩))
    have zeroY : ofList m y i = false := Bool.eq_false_iff.mpr (fun hit => noY (coordinate_in_support hit))
    change ofList m y i + z i = false
    rw [zeroY,ih hz noZ]
    rfl

private theorem support_append (xs ys : Blocks) : support (xs ++ ys) = support xs ++ support ys :=
  List.flatMap_append

private theorem in_group_support {gs : List Blocks} {g : Blocks} (hg : g ∈ gs) :
    support g ⊆ support gs.flatten := by
  intro v hv
  obtain ⟨b,hb,loc⟩ := List.mem_flatMap.mp hv
  exact List.mem_flatMap.mpr ⟨b,List.mem_flatten.mpr ⟨g,hg,hb⟩,loc⟩

private theorem separate_tail {g : Blocks} {gs : List Blocks}
    (h : ∀ b ∈ gs,List.Disjoint (support g) (support b)) :
    List.Disjoint (support g) (support gs.flatten) := by
  apply List.disjoint_left.mpr
  intro i here there
  obtain ⟨b,hb,loc⟩ := List.mem_flatMap.mp there
  obtain ⟨s,hs,inS⟩ := List.mem_flatten.mp hb
  exact (List.disjoint_left.mp (h s hs)) here (List.mem_flatMap.mpr ⟨b,inS,loc⟩)

theorem choices_groups {m : Nat} (gs : List Blocks)
    (apart : gs.Pairwise (fun a b => List.Disjoint (support a) (support b))) (t : Word m) :
    t ∈ choices m gs.flatten ↔
      restrict (support gs.flatten) t = t ∧ ∀ g ∈ gs, restrict (support g) t ∈ choices m g := by
  induction gs generalizing t with
  | nil =>
    change t = 0 ↔ restrict [] t = t ∧ ∀ g ∈ ([] : List Blocks), _
    have zero : restrict [] t = 0 := by
      funext i
      simp [restrict,Bool.zero_eq_false]
    simpa only [zero,List.not_mem_nil,false_implies,implies_true,and_true] using
      (eq_comm : t = 0 ↔ 0 = t)
  | cons g gs ih =>
    obtain ⟨separate,well⟩ := List.pairwise_cons.mp apart
    have disjoint := List.disjoint_left.mp (separate_tail separate)
    rw [List.flatten_cons,Occurrence.choices_append]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      refine ⟨?_,?_⟩
      · funext i
        by_cases used : i.val ∈ support (g ++ gs.flatten)
        · simp only [restrict,used,ite_true]
        · rw [support_append,List.mem_append,not_or] at used
          have az := choices_supported ha i used.1
          have bz := choices_supported hb i used.2
          have no : i.val ∉ support (g ++ gs.flatten) := by simpa only [support_append,List.mem_append,not_or] using used
          simp [restrict,no,Pi.add_apply,az,bz,Bool.zero_eq_false]
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | later
        · have same : restrict (support s) (a + b) = a := by
            funext i
            by_cases hf : i.val ∈ support s
            · simp [restrict,hf,Pi.add_apply,choices_supported hb i (disjoint hf),← Bool.zero_eq_false]
            · simp [restrict,hf,choices_supported ha i hf]
          simpa only [same] using ha
        · have same : restrict (support s) (a + b) = restrict (support s) b := by
            funext i
            by_cases hf : i.val ∈ support s
            · have az := choices_supported ha i (fun hg => disjoint hg (in_group_support later hf))
              simp [restrict,hf,Pi.add_apply,az,← Bool.zero_eq_false]
            · simp [restrict,hf]
          rw [same]
          exact ((ih well b).mp hb).2 s later
    · rintro ⟨overall,each⟩
      let a := restrict (support g) t
      let b := restrict (support gs.flatten) t
      have hb : b ∈ choices m gs.flatten := by
        apply (ih well b).mpr
        refine ⟨?_,?_⟩
        · funext i
          by_cases hi : i.val ∈ support gs.flatten <;> simp [b,restrict,hi]
        · intro s hs
          have eq : restrict (support s) b = restrict (support s) t := by
            funext i
            by_cases hi : i.val ∈ support s
            · simp [b,restrict,hi,in_group_support hs hi]
            · simp [restrict,hi]
          rw [eq]
          exact each s (List.mem_cons_of_mem _ hs)
      refine ⟨a,each g List.mem_cons_self,b,hb,?_⟩
      funext i
      by_cases here : i.val ∈ support g
      · have other := disjoint here
        simp [a,b,restrict,here,other,Pi.add_apply,← Bool.zero_eq_false]
      · by_cases other : i.val ∈ support gs.flatten
        · simp [a,b,restrict,here,other,Pi.add_apply,← Bool.zero_eq_false]
        · have unused : i.val ∉ support (g ++ gs.flatten) := by simp [support_append,here,other]
          have value := congrFun overall i
          rw [restrict,ite_eq_right unused] at value
          simpa [a,b,restrict,here,other,Pi.add_apply,← Bool.zero_eq_false] using value

theorem choices_perm {m : Nat} {bs cs : Blocks} (order : bs.Perm cs) :
    choices m bs = choices m cs := by
  induction order with
  | nil => rfl
  | cons a _ ih => simp only [choices,ih]
  | swap a b rest =>
    ext z
    change (∃ y ∈ b, ∃ w ∈ choices m (a :: rest), ofList m y + w = z) ↔
      (∃ x ∈ a, ∃ w ∈ choices m (b :: rest), ofList m x + w = z)
    constructor
    · rintro ⟨y,hy,_,⟨x,hx,r,hr,rfl⟩,h⟩
      exact ⟨x,hx,_,⟨y,hy,r,hr,rfl⟩,(add_left_comm ..).trans h⟩
    · rintro ⟨x,hx,_,⟨y,hy,r,hr,rfl⟩,h⟩
      exact ⟨y,hy,_,⟨x,hx,r,hr,rfl⟩,(add_left_comm ..).trans h⟩
  | trans _ _ h k => exact h.trans k

def within (q : Instance) : Bool := mask q.1 (support q.2) == q.1

def part (w : Bits) (bs : Blocks) : Instance := (mask w (support bs),bs)

private theorem within_iff (w : Bits) (xs : List Nat) :
    (mask w xs == w) = true ↔ restrict xs (ofList w.length w) = ofList w.length w := by
  rw [beq_iff_eq,← mask_read]
  exact ⟨congrArg _,fun h => by rw [← ofFn_ofList (mask_length w xs),h,ofFn_ofList rfl]⟩

theorem split_exact (q : Instance) :
    RePair.HasSum q ↔ within q = true ∧ ∀ bs ∈ layout q.2, RePair.HasSum (part q.1 bs) := by
  unfold RePair.HasSum
  rw [← choices_perm (layout_perm q.2),choices_groups _ (layout_separated q.2)]
  have normalize (i : Nat) : i ∈ support (layout q.2).flatten ↔ i ∈ support q.2 :=
    ((layout_perm q.2).flatMap_right supportBlock).mem_iff
  have agree : restrict (support (layout q.2).flatten) (ofList q.1.length q.1) =
      restrict (support q.2) (ofList q.1.length q.1) := by
    funext i
    simp only [restrict,normalize]
  rw [agree,← within_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro bs
  apply imp_congr_right
  intro _
  unfold part
  have align (n k : Nat) (h : n = k) (w : Bits) :
      ofList n w ∈ choices n bs ↔ ofList k w ∈ choices k bs := by subst k; rfl
  rw [align _ _ (mask_length q.1 (support bs)),mask_read]

def localResults (q : Instance) : List (Option Bool) :=
  (layout q.2).map (fun bs => adaptive (part q.1 bs))

def combine (answers : List (Option Bool)) : Option Bool :=
  if answers.contains (some false) then some false
  else if answers.contains none then none else some true

def attempt (q : Instance) : Option Bool :=
  if within q then combine (localResults q) else some false

theorem attempt_sound {q : Instance} {v : Bool} (h : attempt q = some v) :
    v = true ↔ RePair.HasSum q := by
  rw [split_exact]
  by_cases fits : within q = true
  · have step : combine (localResults q) = some v := by simpa [attempt,fits] using h
    by_cases no : some false ∈ localResults q
    · obtain ⟨bs,hbs,refute⟩ := List.mem_map.mp no
      have fail : ¬ RePair.HasSum (part q.1 bs) := fun hit => Bool.false_ne_true ((adaptive_exact refute).mpr hit)
      have eq : false = v := Option.some.inj (by simpa [combine,no] using step)
      simp [← eq,fits,show ¬ (∀ z ∈ layout q.2, RePair.HasSum (part q.1 z)) from fun h => fail (h bs hbs)]
    · by_cases pending : none ∈ localResults q
      · simp [combine,no,pending] at step
      · have eq : true = v := Option.some.inj (by simpa [combine,no,pending] using step)
        have good (bs : Blocks) (hbs : bs ∈ layout q.2) : RePair.HasSum (part q.1 bs) := by
          have present := List.mem_map_of_mem (f := fun bs => adaptive (part q.1 bs)) hbs
          cases out : adaptive (part q.1 bs) with
          | none => exact (pending (out ▸ present)).elim
          | some bit =>
            cases bit with
            | false => exact (no (out ▸ present)).elim
            | true => exact (adaptive_exact out).mp rfl
        simpa [← eq,fits] using good
  · have eq : false = v := Option.some.inj (by simpa [attempt,fits] using h)
    simp [← eq,fits]

theorem attempt_total {q : Instance} (localTotal : ∀ bs ∈ layout q.2, ∃ v, adaptive (part q.1 bs) = some v) :
    ∃ v, attempt q = some v := by
  by_cases fits : within q = true
  · have notPending : none ∉ localResults q := by
      intro pending
      obtain ⟨bs,hbs,out⟩ := List.mem_map.mp pending
      obtain ⟨v,hv⟩ := localTotal bs hbs
      rw [hv] at out
      contradiction
    by_cases no : some false ∈ localResults q
    · exact ⟨false,by simp [attempt,fits,combine,no]⟩
    · exact ⟨true,by simp [attempt,fits,combine,no,notPending]⟩
  · exact ⟨false,by simp [attempt,fits]⟩

theorem attempt_total_localCuts {q : Instance}
    (small : ∀ bs ∈ layout q.2,
      let p := part q.1 bs
      ∀ i ≤ p.2.length,
        cutRank (span p.1.length (p.2.take i).flatten) (span p.1.length (p.2.drop i).flatten) ≤
          Nat.log 2 ((encInstance p).length+1)) : ∃ v, attempt q = some v := by
  exact attempt_total (fun bs h => adaptive_total_log (small bs h))

end BooleanWitnessAlgebra.Conditional.Syndrome.CoordinateComponents

