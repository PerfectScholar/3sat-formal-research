import ResidualWidePairMatchingCofactor
import ResidualWidePairCapacityNative
import ResidualUniqueAutarky

/-! Count distinct rows seen by each conflict pivot. This tests the
obstruction without storing pair edges or expanding triples of offers. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open DistinctSupports
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit)

set_option maxHeartbeats 2150000
attribute [local irreducible] ComputableInPolyTime

def conflictBit (t : CNF Nat) (l r : Lit) : Bool :=
  l == r.negate ||
    (l.1 != r.1 && t.any fun q => q.contains l.negate && q.contains r.negate)

theorem conflictBit_exact (t : CNF Nat) (l r : Lit) :
    conflictBit t l r = true ↔ Conflict t l r := by
  simp only [conflictBit,Conflict,JointClause,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne,List.any_eq_true,List.contains_iff_mem]

def neighborIndices (t : CNF Nat) (pool : List ChoicePair.Choice) (l : Lit) : List Nat :=
  ((pool.filter fun a => conflictBit t l a.2).map Prod.fst).dedup

def obstructionCheck (p : CNF Nat × CNF Nat) : Bool :=
  let pool := ChoicePair.options p.2.zipIdx
  pool.any fun a => decide (1 < (neighborIndices p.1 pool a.2).length)

def cofactorObstruction (p : CNF Nat × Lit) : Bool :=
  let g := p.1.restrict p.2.1 p.2.2
  obstructionCheck (base g,wideRows g)

private theorem neighbor_mem {t : CNF Nat} {pool : List ChoicePair.Choice} {l : Lit} {i : Nat} :
    i ∈ neighborIndices t pool l ↔ ∃ a ∈ pool,Conflict t l a.2 ∧ a.1 = i := by
  simp only [neighborIndices,List.mem_dedup,List.mem_map,List.mem_filter,conflictBit_exact]
  exact ⟨fun ⟨a,⟨ha,ab⟩,eq⟩ => ⟨a,ha,ab,eq⟩,
    fun ⟨a,ha,ab,eq⟩ => ⟨a,⟨ha,ab⟩,eq⟩⟩

private theorem long_iff {ns : List Nat} (unique : ns.Nodup) :
    1 < ns.length ↔ ∃ a ∈ ns,∃ b ∈ ns,a ≠ b := by
  constructor
  · intro many
    rcases ns with _ | ⟨a,_ | ⟨b,rest⟩⟩
    · simp at many
    · simp at many
    · exact ⟨a,by simp,b,by simp,fun same =>
        (List.nodup_cons.mp unique).1 (by simp [same])⟩
  · rintro ⟨a,ha,b,hb,diff⟩
    have sub : ([a,b] : List Nat) ⊆ ns := by
      intro x hx
      rcases List.mem_pair.mp hx with rfl | rfl
      · exact ha
      · exact hb
    change 2 ≤ ns.length
    exact (show ([a,b] : List Nat).Nodup by simp [diff]).length_le_of_subset sub

private theorem conflict_class {t : CNF Nat} (shape : Shape t) {l r : Lit}
    (bad : Conflict t l r) : classOf t l.1 = classOf t r.1 := by
  rcases bad with op | ⟨_,q,hq,hl,hr⟩
  · exact congrArg (classOf t) ((opposite_exact l r).mp op).1
  · exact (classOf_exact shape l.1 r.1).mpr (.inr ⟨q,hq,
      support_mem.mpr ⟨l.negate,hl,rfl⟩,support_mem.mpr ⟨r.negate,hr,rfl⟩⟩)

private theorem option_location {rows : CNF Nat} {a : ChoicePair.Choice}
    (used : a ∈ ChoicePair.options rows.zipIdx) :
    ∃ i : Fin rows.length,a.1 = i.val ∧ a.2 ∈ rows[i.val] := by
  obtain ⟨d,hd,appears⟩ := List.mem_flatMap.mp used
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp appears
  obtain ⟨sz,atRow⟩ := ChoiceMatching.read_zip hd
  exact ⟨⟨d.2,sz⟩,rfl,atRow.symm ▸ hl⟩

private theorem conflict_distinct_rows {t rows : CNF Nat} (shape : Shape t)
    (menus : Menus rows (classOf t)) {a b : ChoicePair.Choice}
    (ha : a ∈ ChoicePair.options rows.zipIdx) (hb : b ∈ ChoicePair.options rows.zipIdx)
    (bad : Conflict t a.2 b.2) : a.1 ≠ b.1 := by
  intro equal
  obtain ⟨i,ai,ar⟩ := option_location ha
  obtain ⟨j,bj,br⟩ := option_location hb
  obtain rfl : i = j := Fin.ext (ai.symm.trans (equal.trans bj))
  have present : rows[i.val] ∈ rows := List.getElem_mem i.isLt
  have injective := (List.nodup_map_iff_inj_on (menus_nodup menus _ present)).mp
    (menus.separated _ present)
  have eq : a.2 = b.2 := injective a.2 ar b.2 br (conflict_class shape bad)
  exact conflict_irrefl t b.2 (eq ▸ bad)

theorem obstructionCheck_exact {t rows : CNF Nat} (shape : Shape t)
    (menus : Menus rows (classOf t)) :
    obstructionCheck (t,rows) = true ↔ Obstruction t rows := by
  let pool := ChoicePair.options rows.zipIdx
  have lengthTest (l : Lit) : 1 < (neighborIndices t pool l).length ↔
      ∃ i ∈ neighborIndices t pool l,∃ j ∈ neighborIndices t pool l,i ≠ j :=
    long_iff (List.nodup_dedup _)
  constructor
  · intro hit
    obtain ⟨b,hb,count⟩ := List.any_eq_true.mp hit
    obtain ⟨i,hi,j,hj,different⟩ := (lengthTest b.2).mp (of_decide_eq_true count)
    obtain ⟨a,ha,ab,ai⟩ := neighbor_mem.mp hi
    obtain ⟨c,hc,bc,cj⟩ := neighbor_mem.mp hj
    refine ⟨a,ha,b,hb,c,hc,conflict_distinct_rows shape menus ha hb (conflict_symm ab),
      conflict_distinct_rows shape menus hb hc bc,?_,conflict_symm ab,bc⟩
    exact fun same => different (ai.symm.trans (same.trans cj))
  · rintro ⟨a,ha,b,hb,c,hc,_,_,apart,ab,bc⟩
    have low : 1 < (neighborIndices t pool b.2).length := (lengthTest b.2).mpr
      ⟨a.1,neighbor_mem.mpr ⟨a,ha,conflict_symm ab,rfl⟩,
        c.1,neighbor_mem.mpr ⟨c,hc,bc,rfl⟩,apart⟩
    exact List.any_eq_true.mpr ⟨b,hb,decide_eq_true low⟩

theorem cofactorObstruction_exact {f : CNF Nat} (geometry : LinearlyPlaced f) (v : Nat) (b : Bool) :
    cofactorObstruction (f,(v,b)) = true ↔ inspect (f.restrict v b) = none :=
  (obstructionCheck_exact (singleton_frame_shape geometry v b) (singleton_frame_menus geometry v b)).trans
    (singleton_declines_iff geometry v b).symm

private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev P := encPair C C
private abbrev V := encPair encUnary L
private abbrev Vs := encList V
private abbrev Args := encPair C (encPair L L)

private theorem conflictBit_poly :
    ComputableInPolyTime (fun p : CNF Nat × (Lit × Lit) => conflictBit p.1 p.2.1 p.2.2) Args encBool := by
  let query := snd C (encPair L L)
  have flip : ComputableInPolyTime (fun l : Lit => l.negate) L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  let l := query.fst'
  let r := query.snd'
  let q := fst Args R
  let row := snd Args R
  have hit := anyWithInput (test := fun (p : CNF Nat × (Lit × Lit)) row =>
      row.contains p.2.1.negate && row.contains p.2.2.negate) (fst C (encPair L L))
    (bool_and' (contains row (flip.comp (l.comp q))) (contains row (flip.comp (r.comp q))))
  exact bool_or' (beq l (flip.comp r)) (bool_and' (bool_not.comp (beq l.fst' r.fst')) hit)

private theorem neighborIndices_poly : ComputableInPolyTime
    (fun p : (CNF Nat × List ChoicePair.Choice) × Lit => neighborIndices p.1.1 p.1.2 p.2)
    (encPair (encPair C Vs) L) (encList encUnary) := by
  let input := encPair (encPair C Vs) L
  let p := fst input V
  let v := snd input V
  let kept := filterWithInput (test := fun (p : (CNF Nat × List ChoicePair.Choice) × Lit) (a : ChoicePair.Choice) =>
      conflictBit p.1.1 p.2 a.2) (fst (encPair C Vs) L).snd'
    (conflictBit_poly.comp (p.fst'.fst'.prod (p.snd'.prod v.snd')))
  exact (CanonicalResidual.AutarkyProfile.dedup_poly encUnary).comp
    ((ComputableInPolyTime.map (fst encUnary L)).comp kept)

theorem obstructionCheck_poly : ComputableInPolyTime obstructionCheck P encBool := by
  have pool := ChoicePair.options_poly.comp ((zipIdx R).comp (snd C C))
  let x := fst P V
  let a := snd P V
  let count := (length_list encUnary).comp (neighborIndices_poly.comp ((x.fst'.prod (pool.comp x)).prod a.snd'))
  exact anyWithInput (test := fun (p : CNF Nat × CNF Nat) (a : ChoicePair.Choice) =>
    decide (1 < (neighborIndices p.1 (ChoicePair.options p.2.zipIdx) a.2).length)) pool (unary_le' (const 2) count)

theorem cofactorObstruction_poly : ComputableInPolyTime cofactorObstruction (encPair C L) encBool := by
  have one := cons' (snd C L) (const ([] : Clause Nat))
  have g := FloodClosure.restrictList_poly.comp ((fst C L).prod one)
  have basePoly : ComputableInPolyTime base C C := filter (unary_le' (length_list L) (const 2))
  have widePoly : ComputableInPolyTime wideRows C C := filter (unary_lt' (const 2) (length_list L))
  exact (obstructionCheck_poly.comp ((basePoly.comp g).prod (widePoly.comp g))).of_enc_eq (fun _ => rfl)

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame

