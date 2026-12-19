import ResidualScopeCubicEquations
import ResidualScopeQuadraticMomentsBarrier
import ResidualScopeQuadraticConditioningBarrier

/-! A shared cubic assignment survives every linear unsigned ternary family. -/
namespace CanonicalResidual.NAE.CubicMoments

open Cslib.Logic.PL Cslib.Complexity
open SharedSelectors (Lit)
open QuadraticMoments (atom pair formalMoments)

def Linear (es : Hypergraph) : Prop :=
  ∀ e ∈ es, ∀ f ∈ es, e ≠ f → (e ∩ f).card ≤ 1

def pseudo (es : Hypergraph) (i : Nat) : Bool :=
  if i % 2 = 0 then formalMoments (i/2) else decide (names (decode i) ∉ es)

theorem pseudo_lower (es : Hypergraph) (i : Nat) :
    pseudo es (lower i) = formalMoments i := by
  simp [pseudo,lower,show 2*i/2=i by omega]

theorem pseudo_pair (es : Hypergraph) (x y : Nat) :
    pseudo es (lower (pair x y)) = decide (x ≠ y) := by
  rw [pseudo_lower,QuadraticMoments.formalMoments_pair]

theorem pseudo_atom (es : Hypergraph) (x : Nat) : pseudo es (lower (atom x)) = false := by
  simpa [pair] using pseudo_pair es x x

theorem pseudo_distinct (es : Hypergraph) {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    pseudo es (triple x y z) = decide (({x,y,z} : Finset Nat) ∉ es) := by
  simp only [triple,xy,xz,yz,ite_false,pseudo,ite_eq_right (oddCode_odd _),decode_oddCode,ordered_names]

private theorem triangle_other {es : Hypergraph} (linear : Linear es) {e : Finset Nat} (used : e ∈ es)
    {x y w : Nat} (xy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) (hw : w ∉ e) :
    ({w,x,y} : Finset Nat) ∉ es := by
  intro second
  have diff : e ≠ ({w,x,y} : Finset Nat) := by
    intro same
    exact hw (same.symm ▸ (by simp : w ∈ ({w,x,y} : Finset Nat)))
  have one := linear e used _ second diff
  exact xy (Finset.card_le_one_iff.mp one (Finset.mem_inter.mpr ⟨hx,by simp⟩)
    (Finset.mem_inter.mpr ⟨hy,by simp⟩))

theorem unsigned_corner {es : Hypergraph} {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (e : ({x,y,z} : Finset Nat) ∈ es) (b : Bool) :
    (corner ((x,b),(y,b),(z,b))).Holds (pseudo es) := by
  have gone : pseudo es (triple x y z) = false := by rw [pseudo_distinct es xy xz yz]; simp [e]
  cases b
  · simp [corner,AffineEquation.Holds,emit,gone,pseudo_pair,pseudo_atom,xy,xz,yz]
    decide
  · simp [corner,AffineEquation.Holds,emit,gone]

theorem unsigned_multiple {es : Hypergraph} (linear : Linear es) {x y z : Nat}
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (e : ({x,y,z} : Finset Nat) ∈ es) (b : Bool) (v : Nat) :
    (multiple ((x,b),(y,b),(z,b)) v).Holds (pseudo es) := by
  have form :
      (multiple ((x,b),(y,b),(z,b)) v).Holds (pseudo es) ↔
        (pseudo es (triple v x y) + (pseudo es (triple v x z) + (pseudo es (triple v y z) + 0))) +
          (decide (v ≠ x) + 0) + (decide (v ≠ y) + 0) + (decide (v ≠ z) + 0) + (false + 0) = false := by
    have same (d : Bool) : (d == d) = true := by cases d <;> rfl
    cases b <;> simp only [multiple,AffineEquation.Holds,emit,same,Bool.and_self,
      ite_true,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      pseudo_pair,pseudo_atom]
  rw [form]
  by_cases vx : v = x
  · subst v
    rw [pseudo_distinct es xy xz yz]
    simp [triple,pseudo_pair,xy,xz,e]
    decide
  · by_cases vy : v = y
    · subst v
      have mem : ({y,x,z} : Finset Nat) ∈ es := by simpa only [Finset.insert_comm x y] using e
      rw [pseudo_distinct es xy.symm yz xz]
      simp [triple,pseudo_pair,xy.symm,yz,mem]
      decide
    · by_cases vz : v = z
      · subst v
        have eq : ({z,x,y} : Finset Nat) = {x,y,z} := by ext w; simp; tauto
        have mem := eq.symm ▸ e
        rw [pseudo_distinct es xz.symm yz.symm xy]
        simp [triple,pseudo_pair,xz.symm,yz.symm,mem]
        decide
      · have off : v ∉ ({x,y,z} : Finset Nat) := by simp [vx,vy,vz]
        have hxy := triangle_other linear e xy (by simp) (by simp) off
        have hxz := triangle_other linear e xz (by simp) (by simp) off
        have hyz := triangle_other linear e yz (by simp) (by simp) off
        rw [pseudo_distinct es vx vy xy,pseudo_distinct es vx vz xz,pseudo_distinct es vy vz yz]
        simp [hxy,hxz,hyz,vx,vy,vz]
        decide

def UniformRows (es : Hypergraph) (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∃ x y z : Nat, ∃ b : Bool, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ({x,y,z} : Finset Nat) ∈ es ∧ r = [(x,b),(y,b),(z,b)]

theorem unsigned_board_model {es : Hypergraph} {f : CNF Nat} (linear : Linear es)
    (uniform : UniformRows es f) : (equations f).Holds (pseudo es) := by
  intro e seen
  rcases List.mem_append.mp seen with back | extra
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp back
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨x,y,z,b,xy,xz,yz,_,rfl⟩ := uniform r hr
    change (liftEquation (QuadraticMoments.triangle (x,b) (y,b) (z,b))).Holds (pseudo es)
    have own := QuadraticMoments.common_sign xy xz yz b
    simpa only [AffineEquation.Holds,liftEquation,List.map_map,Function.comp_def,pseudo_lower] using own
  · obtain ⟨r,hr,used⟩ := List.mem_flatMap.mp extra
    obtain ⟨x,y,z,b,xy,xz,yz,edge,rfl⟩ := uniform r hr
    change e ∈ corner ((x,b),(y,b),(z,b)) ::
      (CNF.distinctVars f).map (multiple ((x,b),(y,b),(z,b))) at used
    rcases List.mem_cons.mp used with rfl | mul
    · exact unsigned_corner xy xz yz edge b
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp mul
      exact unsigned_multiple linear xy xz yz edge b v

theorem unsigned_refuter_declines {es : Hypergraph} {f : CNF Nat} (linear : Linear es)
    (uniform : UniformRows es f) : refutes f = false := by
  have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨pseudo es,unsigned_board_model linear uniform⟩
  simp [refutes,yes]

private theorem double_injective : Function.Injective (fun x : Nat => 2*x) := by
  intro x y same
  change 2*x = 2*y at same
  omega

def liftedFamily (es : Hypergraph) : Hypergraph := es.image (fun e => e.image (2* ·))

theorem lifted_linear {es : Hypergraph} (linear : Linear es) : Linear (liftedFamily es) := by
  intro e he f hf dif
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
  rw [← Finset.image_inter,Finset.card_image_of_injective _ double_injective]
  · exact linear a ha b hb (fun eq => dif (congrArg _ eq))
  · exact double_injective

theorem compiled_uniform_rows {es : Hypergraph} (uniform : ThreeUniform es) :
    UniformRows (liftedFamily es) (SharedSelectors.compile (encode es)) := by
  rw [QuadraticMoments.pure_compile uniform]
  intro r hr
  obtain ⟨s,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨e,he,b,rfl⟩ := mem_encode.mp used
  obtain ⟨x,y,z,xy,xz,yz,shape,order,_⟩ := QuadraticMoments.edge_form (uniform e he)
  have lifted : ({2*x,2*y,2*z} : Finset Nat) ∈ liftedFamily es := by
    have own := Finset.mem_image_of_mem (fun e : Finset Nat => e.image (2* ·)) he
    rwa [shape,Finset.image_insert,Finset.image_insert,Finset.image_singleton] at own
  refine ⟨2*x,2*y,2*z,b,double_injective.ne xy,double_injective.ne xz,double_injective.ne yz,lifted,?_⟩
  simp [NAE.row,order,SharedSelectors.lift]

theorem sparse_expanding_cubic (cap : Nat) :
    ∃ es : Hypergraph, ThreeUniform es ∧ LargeUnions es (max 2 cap) ∧
      ¬ (encode es).Satisfiable ∧ refutes (SharedSelectors.compile (encode es)) = false := by
  obtain ⟨es,uniform,expands,bad⟩ := SparseConstruction.exists_expanding_uncolorable (max 2 cap)
  have linear : Linear es := fun e he f hf dif =>
    pair_overlap_of_expand uniform expands (le_max_left _ _) he hf dif
  refine ⟨es,uniform,expands,?_,
    unsigned_refuter_declines (lifted_linear linear) (compiled_uniform_rows uniform)⟩
  rintro ⟨a,model⟩
  exact bad ⟨a,eval_encode.mp model⟩

theorem sparse_cubic_incomplete :
    ∃ f : CNF Nat, (∀ r ∈ f, r.length = 3) ∧ ¬ f.Satisfiable ∧
      refutes (SharedSelectors.compile f) = false := by
  obtain ⟨es,uniform,_,bad,passes⟩ := sparse_expanding_cubic 2
  exact ⟨encode es,fun r hr => (uniform_encode es uniform r hr).1,bad,passes⟩

end CanonicalResidual.NAE.CubicMoments
