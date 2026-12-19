import ResidualChoiceSideProjection
import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree.Size

/-! Encode a CNF as disjoint retained pairs and one conflict per eliminated option. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker

open Cslib.Logic.PL Cslib.Complexity
open ConflictTransversal (Vertex actual block block_iff blocks blocks_partition rowSites site_iff sites sites_values)

abbrev Lit := Literal Nat

def leftName (l : Lit) : Nat := 4*l.1 + if l.2 then 2 else 0
def rightName (s : Vertex) : Nat := 2*ThreeSATThree.numberCopy (0,s.1,s.2)+1
def blocker (l : Lit) : Nat := leftName (l.1,!l.2)

theorem leftName_injective : Function.Injective leftName := by
  rintro ⟨v,b⟩ ⟨w,c⟩ h
  cases b <;> cases c <;> simp [leftName] at h ⊢ <;> omega

theorem rightName_injective : Function.Injective rightName := by
  rintro ⟨i,j⟩ ⟨k,t⟩ h
  have eq : ThreeSATThree.numberCopy (0,i,j) = ThreeSATThree.numberCopy (0,k,t) := by
    change 2*ThreeSATThree.numberCopy (0,i,j)+1 = 2*ThreeSATThree.numberCopy (0,k,t)+1 at h
    omega
  exact congrArg Prod.snd (ThreeSATThree.numberCopy_injective eq)

theorem blocker_injective : Function.Injective blocker := by
  rintro ⟨v,b⟩ ⟨w,c⟩ eq
  have h := leftName_injective eq
  simpa using h

private theorem left_even (l : Lit) : leftName l % 2 = 0 := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [leftName] <;> omega

private theorem right_odd (s : Vertex) : rightName s % 2 = 1 := by unfold rightName; omega

def pair (v : Nat) : Row := [leftName (v,false),leftName (v,true)]
def pairs (f : CNF Nat) : Rows := f.distinctVars.map pair
def menus (f : CNF Nat) : Rows := (blocks f).map (List.map rightName)
def arcs (f : CNF Nat) : Edges := (sites f).map fun s => (blocker s.2,rightName s.1)
def compile (f : CNF Nat) : Choices := (arcs f,pairs f,menus f)

theorem in_pairs {f : CNF Nat} {v : Nat} :
    v ∈ (pairs f).flatten ↔ ∃ l : Lit, l.1 ∈ f.vars ∧ v = leftName l := by
  constructor
  · intro hit
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp hit
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
    have seen := CNF.mem_distinctVars.mp hx
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact ⟨(x,false),seen,rfl⟩
    · exact ⟨(x,true),seen,rfl⟩
  · rintro ⟨⟨x,s⟩,hx,rfl⟩
    exact List.mem_flatten.mpr ⟨pair x,List.mem_map_of_mem (CNF.mem_distinctVars.mpr hx),
      by cases s <;> simp [pair]⟩

theorem menus_flatten (f : CNF Nat) : (menus f).flatten = (blocks f).flatten.map rightName := by
  rw [menus,List.map_flatten]

theorem pairs_disjoint (f : CNF Nat) : (pairs f).flatten.Nodup := by
  change (f.distinctVars.flatMap pair).Nodup
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro v _
    have diff : leftName (v,false) ≠ leftName (v,true) := fun eq => by
      have := leftName_injective eq
      simp at this
    simpa [pair] using diff
  · apply (CNF.nodup_distinctVars f).imp
    intro a b diff
    change List.Disjoint (pair a) (pair b)
    rw [List.disjoint_left]
    intro x ax bx
    have belongs (v : Nat) (hx : x ∈ pair v) : ∃ s : Bool, x = leftName (v,s) := by
      simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hx
      exact hx.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨p,hp⟩ := belongs a ax
    obtain ⟨q,hq⟩ := belongs b bx
    exact diff (congrArg Prod.fst (leftName_injective (hp.symm.trans hq)))

theorem menus_disjoint (f : CNF Nat) : (menus f).flatten.Nodup := by
  rw [menus_flatten]
  exact (blocks_partition f).map (fun _ _ h => rightName_injective h)

private theorem rowSites_positions (p : Clause Nat × Nat) : (rowSites p).map Prod.fst = block p := by
  unfold rowSites block
  rw [List.map_map,List.range_eq_range',← List.zipIdx_map_snd 0 p.1,List.map_map]
  rfl

theorem right_arcs (f : CNF Nat) : (arcs f).map Prod.snd = (menus f).flatten := by
  have positions : (sites f).map Prod.fst = (blocks f).flatten := by
    unfold sites blocks
    rw [List.map_flatMap]
    simp only [rowSites_positions,List.flatMap_def]
  calc
    (arcs f).map Prod.snd = ((sites f).map Prod.fst).map rightName := by
      simp [arcs,List.map_map,Function.comp_def]
    _ = (menus f).flatten := by rw [positions,menus_flatten]

theorem arc_iff {f : CNF Nat} {x y : Nat} :
    (x,y) ∈ arcs f ↔ ∃ s : Vertex, ∃ l : Lit,
      actual f s = some l ∧ x = blocker l ∧ y = rightName s := by
  simp only [arcs,List.mem_map]
  constructor
  · rintro ⟨⟨s,l⟩,found,eq⟩
    exact ⟨s,l,site_iff.mp found,(congrArg Prod.fst eq).symm,(congrArg Prod.snd eq).symm⟩
  · rintro ⟨s,l,found,rfl,rfl⟩
    exact ⟨(s,l),site_iff.mpr found,rfl⟩

private theorem mem_site_var {f : CNF Nat} {s : Vertex} {l : Lit} (seen : actual f s = some l) :
    l.1 ∈ f.vars := by
  have lit : l ∈ f.flatten := by
    rw [← sites_values]
    exact List.mem_map_of_mem (site_iff.mpr seen)
  exact List.mem_map_of_mem lit

theorem compile_oriented (f : CNF Nat) (wide : ∀ r ∈ f, r.length ≤ 3) : Oriented (compile f) := by
  constructor
  · intro x hx hy
    obtain ⟨l,_,rfl⟩ := in_pairs.mp hx
    change leftName l ∈ (menus f).flatten at hy
    rw [menus_flatten] at hy
    obtain ⟨s,_,eq⟩ := List.mem_map.mp hy
    have masks := congrArg (· % 2) eq
    simp only [left_even,right_odd] at masks
    omega
  · rintro ⟨x,y⟩ he
    obtain ⟨s,l,seen,rfl,rfl⟩ := arc_iff.mp he
    have present := mem_site_var seen
    refine ⟨in_pairs.mpr ⟨(l.1,!l.2),present,rfl⟩,?_⟩
    change rightName s ∈ (menus f).flatten
    rw [menus_flatten]
    exact List.mem_map_of_mem (ConflictTransversal.site_in_blocks (site_iff.mpr seen))
  · intro r hr
    obtain ⟨base,hb,rfl⟩ := List.mem_map.mp hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    simpa [block] using wide p.1 (List.fst_mem_of_mem_zipIdx hp)

theorem size_compile (f : CNF Nat) :
    (compile f).2.1.length = f.distinctVars.length ∧
    (compile f).2.2.length = f.length ∧ (compile f).1.length = f.flatten.length := by
  refine ⟨by simp [compile,pairs],by simp [compile,menus,blocks],?_⟩
  simpa [compile,arcs] using congrArg List.length (sites_values f)

theorem arc_counts (f : CNF Nat) (l : Lit) :
    ((arcs f).map Prod.fst).count (blocker l) = f.flatten.count l := by
  have same : (arcs f).map Prod.fst = ((sites f).map Prod.snd).map blocker := by
    simp [arcs,List.map_map,Function.comp_def]
  rw [same,sites_values,List.count_map_of_injective _ _ blocker_injective]

theorem unique_right_arc (f : CNF Nat) {y : Nat} (used : y ∈ (menus f).flatten) :
    ((arcs f).map Prod.snd).count y = 1 := by
  rw [right_arcs]
  have upper := (List.nodup_iff_count_le_one.mp (menus_disjoint f)) y
  have pos := List.count_pos_iff.mpr used
  omega

def decode (a : Nat → Bool) (v : Nat) : Bool := a (leftName (v,true))

theorem decode_exact (f : CNF Nat) {a : Nat → Bool} (model : (source (compile f)).eval a = true) :
    f.eval (decode a) = true := by
  obtain ⟨left,right,clear⟩ := (source_exact a _).mp model
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨i,loc⟩ := List.mem_iff_getElem?.mp hr
  have table : (block (r,i)).map rightName ∈ (compile f).2.2 :=
    List.mem_map_of_mem (List.mem_map_of_mem (List.mem_zipIdx_iff_getElem?.mpr loc))
  obtain ⟨y,hy,on⟩ := right _ table
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hy
  obtain ⟨first,slot⟩ := block_iff.mp hs
  let l := r[s.2]
  have look : actual f s = some l := by simp [actual,first,loc,l]
  have off : a (blocker l) = false := by
    cases h : a (blocker l)
    · rfl
    · have no := clear (blocker l,rightName s) (arc_iff.mpr ⟨s,l,look,rfl,rfl⟩) h
      simp [on] at no
  have meet : ∃ w ∈ pair l.1, a w = true :=
    left _ (List.mem_map_of_mem (CNF.mem_distinctVars.mpr (mem_site_var look)))
  refine (Clause.eval_eq_true_iff ..).mpr ⟨l,List.getElem_mem _,?_⟩
  rcases l with ⟨v,s⟩
  cases s
  · simpa [Literal.eval,decode,blocker] using off
  · change a (leftName (v,false)) = false at off
    obtain ⟨w,hw,ha⟩ := meet
    simp only [pair,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · simp [off] at ha
    · simpa [Literal.eval,decode] using ha

def witness (f : CNF Nat) (a : Nat → Bool) (x : Nat) : Bool :=
  if x % 2 = 0 then a (x/4) == (x%4 == 2)
  else (sites f).any fun s => rightName s.1 == x && s.2.eval a

theorem witness_left (f : CNF Nat) (a : Nat → Bool) (l : Lit) :
    witness f a (leftName l) = (a l.1 == l.2) := by
  rw [witness,ite_eq_left (left_even _)]
  have div : leftName l / 4 = l.1 := by
    rcases l with ⟨v,b⟩
    cases b <;> simp [leftName]
    omega
  have bit : (leftName l % 4 == 2) = l.2 := by
    rcases l with ⟨v,b⟩
    cases b <;> simp [leftName]
  rw [div,bit]

theorem witness_right {f : CNF Nat} (a : Nat → Bool) {s : Vertex} {l : Lit}
    (seen : actual f s = some l) : witness f a (rightName s) = l.eval a := by
  apply Bool.eq_iff_iff.mpr
  simp only [witness,right_odd,one_ne_zero,ite_false,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨⟨t,k⟩,used,eq,holds⟩
    have same : t = s := rightName_injective eq
    subst t
    have sameLit := Option.some.inj ((site_iff.mp used).symm.trans seen)
    simpa only [sameLit] using holds
  · intro yes
    exact ⟨(s,l),site_iff.mpr seen,rfl,yes⟩

theorem witness_exact (f : CNF Nat) {a : Nat → Bool} (model : f.eval a = true) :
    (source (compile f)).eval (witness f a) = true := by
  apply (source_exact _ _).mpr
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    refine ⟨leftName (v,a v),by cases a v <;> simp [pair],?_⟩
    simp [witness_left]
  · intro r hr
    obtain ⟨raw,used,rfl⟩ := List.mem_map.mp hr
    obtain ⟨⟨c,i⟩,hc,rfl⟩ := List.mem_map.mp used
    have row := List.mem_zipIdx_iff_getElem?.mp hc
    have sat := (CNF.eval_eq_true_iff ..).mp model c (List.mem_of_getElem? row)
    obtain ⟨l,hl,ok⟩ := (Clause.eval_eq_true_iff ..).mp sat
    obtain ⟨j,spot⟩ := List.mem_iff_getElem?.mp hl
    have atSite : actual f (i,j) = some l := by simp [actual,row,spot]
    exact ⟨_,List.mem_map_of_mem (block_iff.mpr ⟨rfl,(List.getElem?_eq_some_iff.mp spot).1⟩),
      (witness_right a atSite).trans (by simpa [Literal.eval] using ok)⟩
  · rintro ⟨x,y⟩ he selected
    obtain ⟨s,⟨v,b⟩,found,rfl,rfl⟩ := arc_iff.mp he
    rw [witness_right a found]
    change witness f a (leftName (v,!b)) = true at selected
    rw [witness_left] at selected
    cases b <;> cases h : a v <;> simp [h,Literal.eval] at selected ⊢

theorem compile_sat (f : CNF Nat) : (source (compile f)).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    exact ⟨decode a,decode_exact f model⟩
  · rintro ⟨a,model⟩
    exact ⟨witness f a,witness_exact f model⟩

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker
