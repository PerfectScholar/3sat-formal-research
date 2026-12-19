import ResidualTernaryBoundaryDistinctPrefix
import ResidualTernaryBoundaryBatchBarrier

/-! A signed three-part grid realizes every two pins while each single constraint is genuine. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Grid

open Cslib.Logic.PL Cslib.Complexity
open DistinctPrefix (single single_injective single_model single_names)

abbrev Cell := Nat × Nat × Bool

def leftName (i : Nat) : Nat := 3*i+1

def rightName (j : Nat) : Nat := 3*j+2

def coordinates (m : Nat) : List Cell := (List.range m).product ((List.range m).product [false,true])

def triple (p : Cell) : Triple := ((leftName p.1,p.2.2),(rightName p.2.1,p.2.2),(0,p.2.2))

def block (p : Cell) : Block := single (triple p)

def raw (m : Nat) : CNF Nat := ((coordinates m).map triple).map literals

def bank (m : Nat) : List Block := (coordinates m).map block

theorem coordinates_mem (m : Nat) (i j : Nat) (bit : Bool) : (i,j,bit) ∈ coordinates m ↔ i < m ∧ j < m := by
  cases bit <;> simp [coordinates]

private theorem signs_nodup : ([false,true] : List Bool).Nodup := by decide

theorem coordinates_nodup (m : Nat) : (coordinates m).Nodup :=
  List.nodup_range.product (List.nodup_range.product signs_nodup)

theorem signed_prefix_injective : Function.Injective (headPair ∘ triple) := by
  rintro ⟨i,j,b⟩ ⟨i',j',b'⟩ eq
  have x := congrArg (fun p : Prefix => p.1.1) eq
  have y := congrArg (fun p : Prefix => p.2.1) eq
  have s := congrArg (fun p : Prefix => p.1.2) eq
  change 3*i+1 = 3*i'+1 at x
  change 3*j+2 = 3*j'+2 at y
  have iEq : i = i' := by omega
  have jEq : j = j' := by omega
  change b = b' at s
  subst i' j' b'
  rfl

theorem block_injective : Function.Injective block := fun _ _ eq =>
  signed_prefix_injective (congrArg headPair (single_injective eq))

theorem unique_prefix (m : Nat) : (((coordinates m).map triple).map headPair).Nodup := by
  rw [List.map_map]
  exact (coordinates_nodup m).map signed_prefix_injective

theorem distinct_names (i j : Nat) : leftName i ≠ rightName j ∧ leftName i ≠ 0 ∧ rightName j ≠ 0 := by
  unfold leftName rightName
  omega

theorem genuine_rows (m : Nat) : ∀ t ∈ (coordinates m).map triple, (literals t).Nodup := by
  intro t ht
  obtain ⟨⟨i,j,b⟩,_,rfl⟩ := List.mem_map.mp ht
  obtain ⟨xy,xz,yz⟩ := distinct_names i j
  simp [literals,triple,xy,xz,yz]

theorem start (m : Nat) : prepare (raw m) = ([],bank m) :=
  (DistinctPrefix.prepare_exact_bank _ (unique_prefix m) (genuine_rows m)).trans (by
    simp [bank,block,List.map_map,Function.comp_def])

theorem bank_size (m : Nat) : (bank m).length = 2*m*m := by
  have size {A B : Type} (xs : List A) (ys : List B) :
      (xs.product ys).length = xs.length * ys.length := List.length_product xs ys
  simp [bank,coordinates,size]
  ring

theorem block_names (i j : Nat) (b : Bool) (v : Nat) : v ∈ names (block (i,j,b)) ↔
    v = leftName i ∨ v = rightName j ∨ v = 0 := single_names _ _

theorem block_model (i j : Nat) (b : Bool) (a : Assignment) : Model (block (i,j,b)) a ↔
    a (leftName i) = b ∨ a (rightName j) = b ∨ a 0 = b := by
  rw [block,single_model]
  simp [literals,triple,Clause.eval_cons]

private theorem unused_role (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  fin_cases a <;> fin_cases b <;>
    first | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩

private theorem three_roles (role : Nat → Fin 3) (x y : Nat) (a : Assignment) :
    ∃ t : Assignment, t x = a x ∧ t y = a y ∧
      (∃ c : Fin 3, ∀ v, role v = c → t v = true) ∧ (∃ c : Fin 3, ∀ v, role v = c → t v = false) := by
  classical
  obtain ⟨other,ox,oy⟩ := unused_role (role x) (role y)
  by_cases same : role x = role y
  · obtain ⟨third,tx,apart⟩ := unused_role (role x) other
    have ty : third ≠ role y := same ▸ tx
    let t (v : Nat) := if v = x ∨ v = y then a v else decide (role v = other)
    refine ⟨t,by simp [t],by simp [t],⟨other,?_⟩,⟨third,?_⟩⟩
    · intro v hv
      have nx : v ≠ x := fun eq => ox (eq ▸ hv).symm
      have ny : v ≠ y := fun eq => oy (eq ▸ hv).symm
      simp [t,nx,ny,hv]
    · intro v hv
      have nx : v ≠ x := fun eq => tx (eq ▸ hv).symm
      have ny : v ≠ y := fun eq => ty (eq ▸ hv).symm
      simp [t,nx,ny,hv,apart]
  · by_cases sign : a x = a y
    · let t (v : Nat) := if role v = other then !(a x) else a x
      have first : t x = a x := by simp [t,Ne.symm ox]
      have second : t y = a y := by simp [t,Ne.symm oy,sign]
      have opposite (v) (hv : role v = other) : t v = !(a x) := by simp [t,hv]
      have equal (v) (hv : role v = role x) : t v = a x := by simp [t,hv,Ne.symm ox]
      refine ⟨t,first,second,?_⟩
      cases h : a x
      · exact ⟨⟨other,by simpa [h] using opposite⟩,⟨role x,by simpa [h] using equal⟩⟩
      · exact ⟨⟨role x,by simpa [h] using equal⟩,⟨other,by simpa [h] using opposite⟩⟩
    · let t (v : Nat) := if role v = role x then a x else a y
      have first : t x = a x := by simp [t]
      have second : t y = a y := by simp [t,Ne.symm same]
      have hitX (v) (hv : role v = role x) : t v = a x := by simp [t,hv]
      have hitY (v) (hv : role v = role y) : t v = a y := by simp [t,hv,Ne.symm same]
      refine ⟨t,first,second,?_⟩
      cases px : a x <;> cases py : a y
      · exact (sign (px.trans py.symm)).elim
      · exact ⟨⟨role y,by simpa [py] using hitY⟩,⟨role x,by simpa [px] using hitX⟩⟩
      · exact ⟨⟨role x,by simpa [px] using hitX⟩,⟨role y,by simpa [py] using hitY⟩⟩
      · exact (sign (px.trans py.symm)).elim

private def role (v : Nat) : Fin 3 := ⟨v%3, Nat.mod_lt _ (by decide)⟩

private theorem role_x (i : Nat) : role (leftName i) = 1 := Fin.ext (by change (3*i+1)%3 = 1; omega)

private theorem role_y (j : Nat) : role (rightName j) = 2 := Fin.ext (by change (3*j+2)%3 = 2; omega)

theorem pins (m : Nat) : JointTwoPins (bank m) := by
  intro x y a
  obtain ⟨t,hx,hy,on,off⟩ := three_roles role x y a
  refine ⟨t,hx,hy,?_⟩
  intro g hg
  obtain ⟨⟨i,j,b⟩,_,rfl⟩ := List.mem_map.mp hg
  have whole (s : Bool) : ∃ c : Fin 3, ∀ v, role v = c → t v = s := by cases s; exact off; exact on
  obtain ⟨c,law⟩ := whole b
  apply (block_model i j b t).mpr
  have index : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> decide
  rcases index with rfl | rfl | rfl
  · exact .inr (.inr (law 0 rfl))
  · exact .inl (law _ (role_x i))
  · exact .inr (.inl (law _ (role_y j)))

theorem satisfiable (m : Nat) : raw m ∈ ThreeSAT := by
  obtain ⟨a,_,_,holds⟩ := pins m 0 0 (fun _ => false)
  have full : Holds (prepare (raw m)) a := by rw [start]; exact ⟨rfl,holds⟩
  exact (BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize_exact _).mp
    ⟨a,(prepare_exact _ _).mp full⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Batch.Grid
