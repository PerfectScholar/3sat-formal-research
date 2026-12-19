import ResidualPhaseNeighbourhoodProjection

/-! Form the quotient of a union of represented products without listing their pairs. -/
namespace CanonicalResidual.PhaseJoin.Neighbourhood

open Cslib.Logic.PL

def leftCodes (gs : List Group) : List (CNF Nat) := (gs.flatMap Prod.fst).dedup
def rightCodes (gs : List Group) : List (CNF Nat) := (gs.flatMap Prod.snd).dedup

def Paired (gs : List Group) (l r : CNF Nat) : Prop :=
  ∃ g ∈ gs, l ∈ g.1 ∧ r ∈ g.2

def collectRights (gs : List Group) (l : CNF Nat) : List (CNF Nat) :=
  (gs.filter fun g => g.1.contains l).flatMap Prod.snd

theorem mem_collectRights {gs : List Group} {l r : CNF Nat} :
    r ∈ collectRights gs l ↔ Paired gs l r := by
  simp only [collectRights,Paired,List.mem_flatMap,List.mem_filter,List.contains_iff_mem]
  exact ⟨fun ⟨g,⟨hg,hl⟩,hr⟩ => ⟨g,hg,hl,hr⟩,fun ⟨g,hg,hl,hr⟩ => ⟨g,⟨hg,hl⟩,hr⟩⟩

def signature (gs : List Group) (l : CNF Nat) : List (CNF Nat) :=
  let options := collectRights gs l
  (rightCodes gs).filter fun r => options.contains r

theorem mem_signature {gs : List Group} {l r : CNF Nat} : r ∈ signature gs l ↔ Paired gs l r := by
  simp only [signature,List.mem_filter,List.contains_iff_mem,mem_collectRights]
  exact ⟨And.right,fun h => ⟨by
    obtain ⟨g,hg,_,hr⟩ := h
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨g,hg,hr⟩),h⟩⟩

def signatures (gs : List Group) : List (List (CNF Nat)) :=
  (((leftCodes gs).map (signature gs)).filter (! ·.isEmpty)).dedup

theorem mem_signatures {gs : List Group} {s : List (CNF Nat)} :
    s ∈ signatures gs ↔ ∃ l ∈ leftCodes gs, signature gs l = s ∧ s ≠ [] := by
  have nonempty : (!s.isEmpty) = true ↔ s ≠ [] := by cases s <;> simp
  simp only [signatures,List.mem_dedup,List.mem_filter,List.mem_map,nonempty]
  exact ⟨fun ⟨⟨l,hl,h⟩,nonempty⟩ => ⟨l,hl,h,nonempty⟩,
    fun ⟨l,hl,h,nonempty⟩ => ⟨⟨l,hl,h⟩,nonempty⟩⟩

def regroup (gs : List Group) : List Group :=
  (signatures gs).map fun s => ((leftCodes gs).filter fun l => signature gs l == s,s)

theorem paired_regroup (gs : List Group) (l r : CNF Nat) :
    Paired (regroup gs) l r ↔ Paired gs l r := by
  constructor
  · rintro ⟨g,hg,hl,hr⟩
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hg
    have eq := beq_iff_eq.mp (List.mem_filter.mp hl).2
    exact mem_signature.mp (eq.symm ▸ hr)
  · intro h
    have hm := mem_signature.mpr h
    have nonempty : signature gs l ≠ [] := fun eq => List.not_mem_nil (eq ▸ hm)
    have hl : l ∈ leftCodes gs := by
      obtain ⟨g,hg,hit,_⟩ := h
      exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨g,hg,hit⟩)
    refine ⟨_,List.mem_map.mpr ⟨signature gs l,mem_signatures.mpr ⟨l,hl,rfl,nonempty⟩,rfl⟩,?_,hm⟩
    exact List.mem_filter.mpr ⟨hl,beq_iff_eq.mpr rfl⟩

theorem rightCodes_regroup_subset (gs : List Group) : rightCodes (regroup gs) ⊆ rightCodes gs := by
  intro r hr
  obtain ⟨g,hg,hit⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hr)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  obtain ⟨l,_,rfl,_⟩ := mem_signatures.mp hs
  exact (List.mem_filter.mp hit).1

theorem regroup_single (ls rs : List (CNF Nat)) (hasL : ls ≠ []) (hasR : rs ≠ []) :
    regroup [(ls,rs)] = [(ls.dedup,rs.dedup)] := by
  let gs : List Group := [(ls,rs)]
  have key (l : CNF Nat) (hl : l ∈ leftCodes gs) : signature gs l = rs.dedup := by
    have hit : ls.contains l = true := List.contains_iff_mem.mpr (by simpa [gs,leftCodes] using hl)
    unfold signature
    simp only [gs,rightCodes,collectRights,List.filter_cons,hit,ite_true,List.filter_nil,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact List.filter_eq_self.mpr (fun r hr => List.contains_iff_mem.mpr (List.mem_dedup.mp hr))
  have rNonempty : rs.dedup ≠ [] := by
    cases rs with
    | nil => contradiction
    | cons r rs =>
      have seen : r ∈ (r :: rs).dedup := List.mem_dedup.mpr List.mem_cons_self
      exact fun eq => List.not_mem_nil (eq ▸ seen)
  have cover (s : List (CNF Nat)) (hs : s ∈ signatures gs) : s = rs.dedup := by
    obtain ⟨l,hl,h,_⟩ := mem_signatures.mp hs
    exact h.symm.trans (key l hl)
  have some : rs.dedup ∈ signatures gs := by
    cases ls with
    | nil => contradiction
    | cons l tl =>
      have seen : l ∈ leftCodes gs := by simp [gs,leftCodes]
      exact mem_signatures.mpr ⟨l,seen,key l seen,rNonempty⟩
  have unique : (signatures gs).Nodup := List.nodup_dedup _
  have shape : signatures gs = [rs.dedup] := by
    cases hs : signatures gs with
    | nil => rw [hs] at some; exact (List.not_mem_nil some).elim
    | cons x xs =>
      have head : x = rs.dedup := cover x (hs.symm ▸ List.mem_cons_self)
      rw [head]
      cases xs with
      | nil => rfl
      | cons y ys =>
        have same : y = rs.dedup := cover y (hs.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have no := (List.nodup_cons.mp (hs ▸ unique)).1
        exact (no ((same.trans head.symm) ▸ List.mem_cons_self)).elim
  change (signatures gs).map _ = _
  rw [shape]
  have keep : (leftCodes gs).filter (fun l => signature gs l == rs.dedup) = leftCodes gs :=
    List.filter_eq_self.mpr (fun l hl => beq_iff_eq.mpr (key l hl))
  change [((leftCodes gs).filter (fun l => signature gs l == rs.dedup),rs.dedup)] = _
  rw [keep]
  simp [gs,leftCodes]

abbrev Classification := List (CNF Nat × List (CNF Nat))

def classify (gs : List Group) : Classification := (leftCodes gs).map fun l => (l,signature gs l)

def groupClassified (table : Classification) : List Group :=
  let keys := ((table.map Prod.snd).filter (! ·.isEmpty)).dedup
  keys.map fun s => ((table.filter fun q => q.2 == s).map Prod.fst,s)

theorem groupClassified_classify (gs : List Group) : groupClassified (classify gs) = regroup gs := by
  simp only [groupClassified,classify,regroup,signatures,List.map_map,List.filter_map,Function.comp_def]
  simp only [List.map_id']

def normalize (s : Split) : Split := (s.1,groupClassified (classify s.2))

theorem normalize_groups (s : Split) : (normalize s).2 = regroup s.2 := groupClassified_classify _

theorem regroup_left_nodup (gs : List Group) : ((regroup gs).flatMap Prod.fst).Nodup := by
  simp only [regroup,List.flatMap_map]
  apply List.nodup_flatMap.mpr
  have keys : (signatures gs).Nodup := List.nodup_dedup _
  refine ⟨fun s _ => (List.nodup_dedup _).filter _,keys.imp ?_⟩
  intro s t different l hs ht
  have left := beq_iff_eq.mp (List.mem_filter.mp hs).2
  have right := beq_iff_eq.mp (List.mem_filter.mp ht).2
  exact different (left.symm.trans right)

theorem leftCount_normalize (s : Split) : leftCount (normalize s) ≤ leftCount s := by
  have subset : ((regroup s.2).flatMap Prod.fst).toFinset ⊆ (s.2.flatMap Prod.fst).toFinset := by
    intro l h
    obtain ⟨g,hg,hl⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp h)
    obtain ⟨key,_,rfl⟩ := List.mem_map.mp hg
    exact List.mem_toFinset.mpr (List.mem_dedup.mp (List.mem_filter.mp hl).1)
  have bound := (Finset.card_le_card subset).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup (regroup_left_nodup s.2)] at bound
  simpa only [List.length_flatMap,leftCount,normalize_groups] using bound

theorem eval_normalize (s : Split) (a : Nat → Bool) : eval (normalize s) a = eval s a := by
  have grouped (gs : List Group) : gs.any (fun g => evalGroup g a) = true ↔
      ∃ l r, Paired gs l r ∧ l.eval a = true ∧ r.eval a = true := by
    simp only [evalGroup,List.any_eq_true,Bool.and_eq_true,Paired]
    constructor
    · rintro ⟨g,hg,⟨l,hl,sl⟩,r,hr,sr⟩
      exact ⟨l,r,⟨g,hg,hl,hr⟩,sl,sr⟩
    · rintro ⟨l,r,⟨g,hg,hl,hr⟩,sl,sr⟩
      exact ⟨g,hg,⟨l,hl,sl⟩,r,hr,sr⟩
  change ((_ && _) && (normalize s).2.any _) = ((_ && _) && _)
  rw [normalize_groups]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [grouped,paired_regroup]

def projectNormalized (p : Split × Nat) : Split := normalize (projectLeft p)

theorem leftCount_projectNormalized (p : Split × Nat) : leftCount (projectNormalized p) ≤ 2 * leftCount p.1 := by
  simpa only [projectNormalized,leftCount_projectLeft] using leftCount_normalize (projectLeft p)

theorem projectNormalized_exact {s : Split} {v : Nat} (free : RightFree s v) (a : Nat → Bool) :
    eval (projectNormalized (s,v)) a = true ↔ ∃ b : Bool, eval s (Function.update a v b) = true := by
  simpa only [projectNormalized,eval_normalize] using projectLeft_exact free a

theorem rightFree_projectNormalized {s : Split} {v u : Nat} (free : RightFree s u) :
    RightFree (projectNormalized (s,v)) u := by
  refine ⟨free.1,?_⟩
  intro g hg f hf
  have orig : f ∈ rightCodes s.2 := by
    have seen : f ∈ rightCodes (regroup (projectLeft (s,v)).2) :=
      List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨g,normalize_groups _ ▸ hg,hf⟩)
    have grow := rightCodes_regroup_subset (projectLeft (s,v)).2 seen
    simpa [rightCodes,projectLeft,List.flatMap_map,Function.comp_def] using grow
  obtain ⟨old,hold,member⟩ := List.mem_flatMap.mp (List.mem_dedup.mp orig)
  exact free.2 old hold f member

def runNormalized (s : Split) (order : List Nat) : Split :=
  order.foldl (fun net v => projectNormalized (net,v)) s

def quantify (p : (Nat → Bool) → Prop) (v : Nat) (a : Nat → Bool) : Prop :=
  ∃ b : Bool, p (Function.update a v b)

theorem runNormalized_exact (s : Split) (order : List Nat) (ready : ∀ v ∈ order, RightFree s v)
    (a : Nat → Bool) : eval (runNormalized s order) a = true ↔
      (order.foldl quantify (fun x => eval s x = true)) a := by
  induction order generalizing s with
  | nil => rfl
  | cons v order ih =>
    have free := ready v List.mem_cons_self
    have next : ∀ u ∈ order, RightFree (projectNormalized (s,v)) u := fun u hu =>
      rightFree_projectNormalized (ready u (List.mem_cons_of_mem _ hu))
    have same : (fun x => eval (projectNormalized (s,v)) x = true) = quantify (fun x => eval s x = true) v :=
      funext fun x => propext (projectNormalized_exact free x)
    rw [runNormalized,List.foldl_cons,List.foldl_cons,← runNormalized,ih _ next,same]

theorem leftCount_runNormalized (s : Split) (order : List Nat) :
    leftCount (runNormalized s order) ≤ 2^order.length * leftCount s := by
  induction order generalizing s with
  | nil => simp [runNormalized]
  | cons v order ih =>
    rw [runNormalized,List.foldl_cons,← runNormalized,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact (ih (projectNormalized (s,v))).trans (Nat.mul_le_mul_left _ (leftCount_projectNormalized (s,v)))

end CanonicalResidual.PhaseJoin.Neighbourhood

#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.paired_regroup
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.projectNormalized_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.rightFree_projectNormalized
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.runNormalized_exact
#print axioms CanonicalResidual.PhaseJoin.Neighbourhood.leftCount_runNormalized
