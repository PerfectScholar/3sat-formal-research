import ResidualCyclicWindowRelativeBinarySharedMaskControls

/-! A fixed implication matching can carry all the ordinary rows of a hard mixed image. -/
namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)

set_option maxRecDepth 13000
set_option maxHeartbeats 2200000

def board (k : Nat) : CNF Nat :=
  (List.range k).map (fun i => [(i,false),(k+i,true)])

theorem board_eq_arms (k : Nat) : board k = Control.arms k := by
  apply List.ext_getElem
  · simp [board,Control.arms]
  · intro i hi hj
    simp [board,Control.arms]

theorem board_exact (k : Nat) (a : Nat → Bool) :
    (board k).eval a = true ↔ ∀ i < k, a i = true → a (k+i) = true := by
  rw [board,CNF.eval_map_eq_true_iff]
  simp only [List.mem_range]
  apply forall₂_congr
  intro i _
  cases h : a i <;> simp [Literal.eval,Clause.eval_cons,h]

theorem board_matching (k : Nat) :
    ∀ c ∈ board k, ∀ d ∈ board k, c ≠ d → ∀ l ∈ c, ∀ r ∈ d, l.1 ≠ r.1 := by
  intro c hc d hd distinct l hl r hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
  have iok := List.mem_range.mp hi
  have jok := List.mem_range.mp hj
  have diff : i ≠ j := fun h => distinct (h ▸ rfl)
  rcases List.mem_pair.mp hl with rfl | rfl <;> rcases List.mem_pair.mp hr with rfl | rfl <;>
    dsimp <;> omega

def slots (f : CNF Nat) : Nat := 3*f.length

def sourceName (k v : Nat) := 2*k+v

def valueAt (a : Nat → Bool) (r : Clause Nat) (j : Nat) : Bool :=
  (r[j]?).elim false (Literal.eval a)

def selectAt (a : Nat → Bool) (r : Clause Nat) (j : Nat) : Bool :=
  if j = 0 then valueAt a r 0
  else if j = 1 then !valueAt a r 0 && valueAt a r 1
  else !valueAt a r 0 && !valueAt a r 1 && valueAt a r 2

def parityRow (i : Nat) : AffineEquation Nat := ⟨[3*i,3*i+1,3*i+2],true⟩

def link (k v : Nat) (l : Option (Literal Nat)) : AffineEquation Nat :=
  match l with
  | none => ⟨[k+v],false⟩
  | some l => ⟨[k+v,sourceName k l.1],!l.2⟩

def linksAt (k : Nat) (r : Clause Nat) (i : Nat) : XORSAT.System :=
  [link k (3*i) r[0]?,link k (3*i+1) r[1]?,link k (3*i+2) r[2]?]

def affine (f : CNF Nat) : XORSAT.System :=
  f.zipIdx.flatMap (fun (r,i) => parityRow i :: linksAt (slots f) r i)

def encode (f : CNF Nat) : State := (affine f,board (slots f))

theorem affine_count (f : CNF Nat) : (affine f).length = 4*f.length := by
  simp [affine,List.length_flatMap,linksAt,Nat.mul_comm]

theorem width_at_most_three (f : CNF Nat) : ∀ e ∈ (encode f).1,e.vars.length ≤ 3 := by
  intro e used
  obtain ⟨⟨r,i⟩,_,hit⟩ := List.mem_flatMap.mp used
  simp only [List.mem_cons,linksAt,List.not_mem_nil,or_false] at hit
  rcases hit with eq | eq | eq | eq <;> subst e
  · simp [parityRow]
  all_goals
    unfold link
    split <;> simp

theorem affine_holds (f : CNF Nat) (a : Nat → Bool) :
    (affine f).Holds a ↔ ∀ (r : Clause Nat) (i : Nat), (r,i) ∈ f.zipIdx →
      (parityRow i).Holds a ∧ ∀ j < 3,(link (slots f) (3*i+j) r[j]?).Holds a := by
  simp only [affine,AffineSystem.Holds,List.forall_mem_flatMap,Prod.forall,List.forall_mem_cons,
    linksAt]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro i
  refine imp_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h0,h1,h2,_⟩ j hj
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl
    · simpa only [Nat.add_zero] using h0
    · exact h1
    · exact h2
  · intro h
    exact ⟨by simpa only [Nat.add_zero] using h 0 (by decide),h 1 (by decide),h 2 (by decide),
      fun _ absent => (List.not_mem_nil absent).elim⟩

theorem link_holds (k v : Nat) (l : Option (Literal Nat)) (a : Nat → Bool) :
    (link k v l).Holds a ↔ a (k+v) = l.elim false (Literal.eval (a ∘ sourceName k)) := by
  cases l with
  | none => simp [link,AffineEquation.Holds]
  | some l =>
    obtain ⟨u,b⟩ := l
    cases h : a (k+v) <;> cases hu : a (sourceName k u) <;> cases b <;>
      simp [link,AffineEquation.Holds,Literal.eval,h,hu] <;> decide

theorem eval_three (a : Nat → Bool) (r : Clause Nat) (small : r.length ≤ 3) :
    r.eval a = (valueAt a r 0 || valueAt a r 1 || valueAt a r 2) := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩
  · simp [valueAt,Clause.eval_nil]
  · simp [valueAt,Clause.eval_cons,Clause.eval_nil]
  · simp [valueAt,Clause.eval_cons,Clause.eval_nil]
  · simp [valueAt,Clause.eval_cons,Clause.eval_nil,Bool.or_assoc]
  · simp at small
    omega

private theorem select_sound (a : Nat → Bool) (r : Clause Nat) {j : Nat} (hj : j < 3) :
    selectAt a r j = true → valueAt a r j = true := by
  have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases casesJ with rfl | rfl | rfl <;> simp [selectAt]

private theorem select_parity (a : Nat → Bool) (r : Clause Nat)
    (yes : (valueAt a r 0 || valueAt a r 1 || valueAt a r 2) = true) :
    ([selectAt a r 0,selectAt a r 1,selectAt a r 2] : List Bool).sum = true := by
  cases h0 : valueAt a r 0 <;> cases h1 : valueAt a r 1 <;> cases h2 : valueAt a r 2 <;>
    simp [h0,h1,h2] at yes <;> simp [selectAt,h0,h1,h2] <;> decide

def rowAt (f : CNF Nat) (v : Nat) : Clause Nat := f[v/3]?.getD []

def complete (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v < slots f then selectAt a (rowAt f v) (v%3)
  else if v < 2*slots f then valueAt a (rowAt f (v-slots f)) ((v-slots f)%3)
  else a (v-2*slots f)

private theorem copied_source (f : CNF Nat) (a : Nat → Bool) :
    complete f a ∘ sourceName (slots f) = a := by
  funext v
  simp only [complete,sourceName,Function.comp_apply]
  have h0 : ¬ 2*slots f+v < slots f := by omega
  have h1 : ¬ 2*slots f+v < 2*slots f := by omega
  simp [h0,h1]

private theorem indexed {f : CNF Nat} {r : Clause Nat} {i : Nat} (mem : (r,i) ∈ f.zipIdx) {j : Nat}
    (hj : j < 3) : 3*i+j < slots f ∧ (3*i+j)%3 = j ∧ rowAt f (3*i+j) = r := by
  have named := List.mem_zipIdx_iff_getElem?.mp mem
  have bounds := (List.getElem?_eq_some_iff.mp named).1
  have eq : (3*i+j)/3 = i := by omega
  exact ⟨by unfold slots; omega,by omega,by simp [rowAt,eq,named]⟩

private theorem read_guard (f : CNF Nat) (a : Nat → Bool) {r : Clause Nat} {i j : Nat}
    (mem : (r,i) ∈ f.zipIdx) (hj : j < 3) : complete f a (3*i+j) = selectAt a r j := by
  obtain ⟨bounds,rem,origin⟩ := indexed mem hj
  simp [complete,bounds,rem,origin]

private theorem read_target (f : CNF Nat) (a : Nat → Bool) {r : Clause Nat} {i j : Nat}
    (mem : (r,i) ∈ f.zipIdx) (hj : j < 3) : complete f a (slots f+(3*i+j)) = valueAt a r j := by
  obtain ⟨bounds,rem,origin⟩ := indexed mem hj
  have h0 : ¬ slots f+(3*i+j) < slots f := by omega
  have h1 : slots f+(3*i+j) < 2*slots f := by omega
  simp [complete,h0,h1,rem,origin]

/-- The reduction is exact for every assignment to the original coordinates. -/
theorem projection {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    (∃ b, (encode f).1.Holds b ∧ (encode f).2.eval b = true ∧ b ∘ sourceName (slots f) = a) ↔
      f.eval a = true := by
  constructor
  · rintro ⟨b,rows,frame,read⟩
    have guard := (board_exact _ b).mp frame
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨i,located⟩ := List.mem_iff_getElem?.mp hr
    have used := List.mk_mem_zipIdx_iff_getElem?.mpr located
    obtain ⟨odd,links⟩ := (affine_holds f b).mp rows r i used
    have select : ∃ j < 3,b (3*i+j) = true := by
      by_contra no
      have zero (j : Nat) (hj : j < 3) : b (3*i+j) = false :=
        Bool.eq_false_iff.mpr (fun h => no ⟨j,hj,h⟩)
      have z0 := zero 0 (by decide)
      simp only [Nat.add_zero] at z0
      simp [parityRow,AffineEquation.Holds,z0,zero 1 (by decide),zero 2 (by decide)] at odd
      exact (Bool.false_ne_true (show false = true from odd))
    obtain ⟨j,hj,yes⟩ := select
    have live := guard (3*i+j) (indexed used hj).1 yes
    have same := (link_holds _ _ _ b).mp (links j hj)
    change b (slots f+(3*i+j)) = valueAt (b ∘ sourceName (slots f)) r j at same
    rw [read] at same
    rw [eval_three a r (width r hr)]
    have good := same.symm.trans live
    have casesJ : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases casesJ with rfl | rfl | rfl <;> simp [good]
  · intro model
    refine ⟨complete f a,?_,?_,copied_source f a⟩
    · apply (affine_holds f _).mpr
      intro r i used
      have selected0 := read_guard f a used (show 0 < 3 by decide)
      rw [Nat.add_zero] at selected0
      refine ⟨?_,fun j hj => ?_⟩
      · have accepted := (CNF.eval_eq_true_iff ..).mp model r (List.fst_mem_of_mem_zipIdx used)
        rw [eval_three a r (width r (List.fst_mem_of_mem_zipIdx used))] at accepted
        simp only [parityRow,AffineEquation.Holds,List.map_cons,List.map_nil,selected0,
          read_guard f a used (show 1 < 3 by decide),read_guard f a used (show 2 < 3 by decide)]
        exact select_parity a r accepted
      · apply (link_holds _ _ _ _).mpr
        rw [copied_source]
        exact read_target f a used hj
    · apply (board_exact _ (complete f a)).mpr
      intro v hv
      let i := v/3
      let j := v%3
      have decomp : v = 3*i+j := by dsimp [i,j]; omega
      have inside : i < f.length := by dsimp [i]; unfold slots at hv; omega
      have hj : j < 3 := by dsimp [j]; omega
      let r := f[i]
      have present : (r,i) ∈ f.zipIdx :=
        List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨inside,rfl⟩)
      rw [decomp,read_guard f a present hj,read_target f a present hj]
      exact select_sound a r hj

theorem encode_sat {f : CNF Nat} (width : ∀ r ∈ f,r.length ≤ 3) :
    Satisfiable (encode f) ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,g,frame⟩
    exact ⟨_,(projection width _).mp ⟨b,g,frame,rfl⟩⟩
  · rintro ⟨a,model⟩
    obtain ⟨b,rows,frame,_⟩ := (projection width a).mpr model
    exact ⟨b,rows,frame⟩

#print axioms board_eq_arms
#print axioms board_matching
#print axioms affine_count
#print axioms width_at_most_three
#print axioms projection
#print axioms encode_sat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage
