import ResidualScopeQuadraticConditioning
import ResidualScopeQuadraticRigid

/-! For linear hypergraphs, pinning a scope leaves private pairs on all non-unary edges. -/
namespace CanonicalResidual.NAE.QuadraticMoments

open Cslib.Logic.PL Cslib.Complexity

noncomputable def edgeEquation (e : Finset Nat) : AffineEquation Nat :=
  row (NAE.row e true)

theorem edge_form {e : Finset Nat} (size : e.card = 3) :
    ∃ x y z : Nat, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ e = {x,y,z} ∧ e.toList = [x,y,z] ∧
      ∀ b : Bool, row (NAE.row e b) =
        ⟨[pair x y,pair x z,pair y z,atom x,atom y,atom z],true⟩ := by
  have len : e.toList.length = 3 := by simpa using size
  obtain ⟨x,y,z,order⟩ := List.length_eq_three.mp len
  have noDup := Finset.nodup_toList e
  rw [order] at noDup
  have unique : (x ≠ y ∧ x ≠ z) ∧ y ≠ z := by simpa using noDup
  have shape : e = {x,y,z} := by
    ext i
    rw [← Finset.mem_toList,order]
    simp
  refine ⟨x,y,z,unique.1.1,unique.1.2,unique.2,shape,order,fun b => ?_⟩
  rw [NAE.row,order]
  cases b <;> rfl

theorem edge_eqs {es : Hypergraph} (uniform : ThreeUniform es) {m : Nat → Bool} :
    (equations (encode es)).Holds m ↔ ∀ e ∈ es, (edgeEquation e).Holds m := by
  constructor
  · intro holds e he
    exact holds _ (List.mem_map_of_mem (mem_encode.mpr ⟨e,he,true,rfl⟩))
  · intro all q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    obtain ⟨e,he,b,rfl⟩ := mem_encode.mp hr
    obtain ⟨_,_,_,_,_,_,_,_,form⟩ := edge_form (uniform e he)
    rw [form b,← form true]
    exact all e he

theorem edge_truth {e : Finset Nat} (size : e.card = 3) (a : Nat → Bool) :
    (edgeEquation e).Holds (interpret a) ↔ Mixed e a := by
  obtain ⟨x,y,z,_,_,_,_,order,_⟩ := edge_form size
  have r : NAE.row e true = [(x,true),(y,true),(z,true)] := by simp [NAE.row,order]
  unfold edgeEquation
  rw [r]
  change (triangle (x,true) (y,true) (z,true)).Holds (interpret a) ↔ _
  rw [triangle_exact,← r]
  unfold SharedSelectors.MixedRow
  rw [eval_row,eval_row]
  constructor
  · rintro ⟨⟨u,hu,on⟩,⟨v,hv,off⟩⟩
    exact ⟨u,hu,v,hv,on,by cases h : a v <;> simp_all⟩
  · rintro ⟨u,hu,v,hv,on,off⟩
    exact ⟨⟨u,hu,on⟩,⟨v,hv,by simp [off]⟩⟩

private theorem atom_injective : Function.Injective atom := by
  intro a b same
  unfold atom at same
  omega

private theorem edge_nodup {e : Finset Nat} (size : e.card = 3) : (edgeEquation e).vars.Nodup := by
  obtain ⟨x,y,z,xy,xz,yz,_,_,form⟩ := edge_form size
  have left : pair x y ≠ pair x z := by
    intro same
    have eq := pair_endpoints xy xz same
    have h : y ∈ ({x,z} : Finset Nat) := eq ▸ (by simp : y ∈ ({x,y} : Finset Nat))
    simp [Ne.symm xy,yz] at h
  have mid : pair x y ≠ pair y z := by
    intro same
    have eq := pair_endpoints xy yz same
    have h : x ∈ ({y,z} : Finset Nat) := eq ▸ (by simp : x ∈ ({x,y} : Finset Nat))
    simp [xy,xz] at h
  have right : pair x z ≠ pair y z := by
    intro same
    have eq := pair_endpoints xz yz same
    have h : x ∈ ({y,z} : Finset Nat) := eq ▸ (by simp : x ∈ ({x,z} : Finset Nat))
    simp [xy,xz] at h
  simp [edgeEquation,form,left,mid,right,pair_separate_atom xy,pair_separate_atom xz,
    pair_separate_atom yz,atom_injective.ne xy,atom_injective.ne xz,atom_injective.ne yz]

private theorem pair_mem_edge {e : Finset Nat} (size : e.card = 3) {u v : Nat} (ne : u ≠ v) :
    pair u v ∈ (edgeEquation e).vars ↔ u ∈ e ∧ v ∈ e := by
  obtain ⟨x,y,z,xy,xz,yz,shape,_,form⟩ := edge_form size
  have sub (a b : Nat) (ab : a ≠ b) (ha : a ∈ e) (hb : b ∈ e)
      (eq : pair u v = pair a b) : u ∈ e ∧ v ∈ e := by
    have into : ({a,b} : Finset Nat) ⊆ e := Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩
    have up := pair_endpoints ne ab eq
    exact ⟨into (up ▸ (by simp : u ∈ ({u,v} : Finset Nat))),
      into (up ▸ (by simp : v ∈ ({u,v} : Finset Nat)))⟩
  simp only [edgeEquation,form,List.mem_cons,List.not_mem_nil,or_false,
    pair_separate_atom ne]
  constructor
  · rintro (eq | eq | eq)
    · exact sub x y xy (by simp [shape]) (by simp [shape]) eq
    · exact sub x z xz (by simp [shape]) (by simp [shape]) eq
    · exact sub y z yz (by simp [shape]) (by simp [shape]) eq
  · rintro ⟨hu,hv⟩
    rw [shape] at hu hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      simp_all [pair_comm]

private def FreePair (s : Finset Nat) (i : Nat) : Prop :=
  ∃ x y, x ≠ y ∧ x ∉ s ∧ y ∉ s ∧ i = pair x y

private theorem atom_kept (s : Finset Nat) (v : Nat) : ¬ FreePair s (atom v) := by
  rintro ⟨x,y,ne,_,_,same⟩
  exact pair_separate_atom ne v same.symm

private theorem anchored_kept {s : Finset Nat} {v : Nat} (hv : v ∈ s) (u : Nat) :
    ¬ FreePair s (pair v u) := by
  rintro ⟨x,y,xy,hx,hy,same⟩
  by_cases ne : v = u
  · subst u
    exact atom_kept s v ⟨x,y,xy,hx,hy,by simpa [pair] using same⟩
  · have eq := pair_endpoints ne xy same
    have hit : v ∈ ({x,y} : Finset Nat) := eq ▸ (by simp : v ∈ ({v,u} : Finset Nat))
    rcases Finset.mem_insert.mp hit with rfl | one
    · exact hx hv
    · obtain rfl := Finset.mem_singleton.mp one
      exact hy hv

private theorem rigid_kept {s e : Finset Nat} (size : e.card = 3) (rigid : Rigid s e)
    {k : Nat} (hit : k ∈ (edgeEquation e).vars) : ¬ FreePair s k := by
  rintro ⟨x,y,ne,hx,hy,rfl⟩
  obtain ⟨ex,ey⟩ := (pair_mem_edge size ne).mp hit
  exact ne (Finset.card_le_one_iff.mp rigid (Finset.mem_sdiff.mpr ⟨ex,hx⟩) (Finset.mem_sdiff.mpr ⟨ey,hy⟩))

private theorem rigid_holds {s e : Finset Nat} (size : e.card = 3) (rigid : Rigid s e)
    {a m : Nat → Bool} (pins : Anchored s a m) :
    (edgeEquation e).Holds m ↔ Mixed e (m ∘ atom) := by
  rw [← edge_truth size]
  apply holds_congr
  intro k hk
  have atoms (v : Nat) : m (atom v) = interpret (m ∘ atom) (atom v) :=
    (interpret_atom (m ∘ atom) v).symm
  have pairs {u v : Nat} (diff : u ≠ v) (used : pair u v ∈ (edgeEquation e).vars) :
      m (pair u v) = interpret (m ∘ atom) (pair u v) := by
    rw [interpret_pair]
    change m (pair u v) = (m (atom u) && m (atom v))
    by_cases hu : u ∈ s
    · rw [pins.2 u hu,pins.1 u hu]
    · by_cases hv : v ∈ s
      · rw [pair_comm u v,pins.2 v hv,pins.1 v hv]
        exact Bool.and_comm _ _
      · exact (rigid_kept size rigid used ⟨u,v,diff,hu,hv,rfl⟩).elim
  obtain ⟨x,y,z,xy,xz,yz,_,_,form⟩ := edge_form size
  have support : (edgeEquation e).vars = [pair x y,pair x z,pair y z,atom x,atom y,atom z] := by
    simp [edgeEquation,form]
  rw [support] at hk
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pairs xy (by rw [support]; simp)
  · exact pairs xz (by rw [support]; simp)
  · exact pairs yz (by rw [support]; simp)
  · exact atoms x
  · exact atoms y
  · exact atoms z

/-- With no repeated pair between edges, all remaining obstructions are unary. -/
theorem anchored_iff_rigid {es : Hypergraph} (uniform : ThreeUniform es)
    (linear : ∀ e ∈ es, ∀ f ∈ es, e ≠ f → (e ∩ f).card ≤ 1) (s : Finset Nat) (a : Nat → Bool) :
    (∃ m, (equations (encode es)).Holds m ∧ Anchored s a m) ↔
      ∃ b, Agrees s a b ∧ ∀ e ∈ es, Rigid s e → Mixed e b := by
  constructor
  · rintro ⟨m,model,pins⟩
    exact ⟨m ∘ atom,pins.1,fun e he few =>
      (rigid_holds (uniform e he) few pins).mp ((edge_eqs uniform).mp model e he)⟩
  · rintro ⟨b,same,mixed⟩
    obtain ⟨m,solution,kept⟩ := private_pivot_completion (equations (encode es)) (interpret b)
      (fun i => ¬ FreePair s i) (by
        intro q hq
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        obtain ⟨e,he,flag,rfl⟩ := mem_encode.mp hr
        have edSize := uniform e he
        obtain ⟨_,_,_,_,_,_,_,_,form⟩ := edge_form edSize
        rw [form flag,← form true]
        change ( (edgeEquation e).Holds (interpret b) ∧
            ∀ v ∈ (edgeEquation e).vars, ¬ FreePair s v) ∨ _
        by_cases rigid : Rigid s e
        · exact Or.inl ⟨(edge_truth edSize b).mpr (mixed e he rigid),fun _ => rigid_kept edSize rigid⟩
        · obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge rigid)
          obtain ⟨ue,us⟩ := Finset.mem_sdiff.mp hu
          obtain ⟨ve,vs⟩ := Finset.mem_sdiff.mp hv
          have odd : XORSAT.coefficient (edgeEquation e).vars (pair u v) = true := by
            rw [PhaseJoin.AffineRows.coefficient_mem _ (edge_nodup edSize),List.contains_iff_mem]
            exact (pair_mem_edge edSize ne).mpr ⟨ue,ve⟩
          refine Or.inr ⟨pair u v,odd,fun no => no ⟨u,v,ne,us,vs,rfl⟩,?_⟩
          intro p hp different present
          obtain ⟨rw_,used,rfl⟩ := List.mem_map.mp hp
          obtain ⟨f,hf,bit,rfl⟩ := mem_encode.mp used
          obtain ⟨_,_,_,_,_,_,_,_,other⟩ := edge_form (uniform f hf)
          rw [other bit,← other true] at present different
          have apart : e ≠ f := fun eq => different (eq ▸ rfl)
          obtain ⟨uf,vf⟩ := (pair_mem_edge (uniform f hf) ne).mp present
          exact ne (Finset.card_le_one_iff.mp (linear e he f hf apart)
            (Finset.mem_inter.mpr ⟨ue,uf⟩) (Finset.mem_inter.mpr ⟨ve,vf⟩)))
    have base := anchored_interpret same
    refine ⟨m,solution,fun x hx => (kept _ (atom_kept s x)).trans (base.1 x hx),fun x hx y => ?_⟩
    rw [kept _ (anchored_kept hx y),kept _ (atom_kept s y)]
    exact base.2 x hx y

theorem expanded_anchor_extends {es base : Hypergraph} (uniform : ThreeUniform es)
    (expands : LargeUnions es 4) (included : base ⊆ es) (small : base.card ≤ 2)
    {a : Nat → Bool} (color : Coloring base a) :
    ∃ m, (equations (encode es)).Holds m ∧ Anchored (base.biUnion id) a m := by
  apply (anchored_iff_rigid uniform
    (fun e he f hf ne => pair_overlap_of_expand uniform expands (by decide : 2 ≤ 4) he hf ne) _ a).mpr
  exact expanded_rigid_extension uniform expands included small color

theorem two_supported_anchor_extends {es : Hypergraph} (uniform : ThreeUniform es)
    (linear : ∀ e ∈ es, ∀ f ∈ es, e ≠ f → (e ∩ f).card ≤ 1)
    (s : Finset Nat) (a : Nat → Bool)
    (local_ : ∀ patch ⊆ es, patch.card ≤ 2 → ∃ b, Agrees s a b ∧ Coloring patch b) :
    ∃ m, (equations (encode es)).Holds m ∧ Anchored s a m :=
  (anchored_iff_rigid uniform linear s a).mpr (rigid_extension_of_two s a local_)

theorem sparse_all_anchors_extend :
    ∃ es : Hypergraph, ThreeUniform es ∧ ¬ (∃ a, Coloring es a) ∧
      ∀ base ⊆ es, base.card ≤ 2 → ∀ a, Coloring base a →
        ∃ m, (equations (encode es)).Holds m ∧ Anchored (base.biUnion id) a m := by
  obtain ⟨es,uniform,expands,unsat⟩ := SparseConstruction.exists_expanding_uncolorable 4
  exact ⟨es,uniform,unsat,fun base included small _ color =>
    expanded_anchor_extends uniform expands included small color⟩

end CanonicalResidual.NAE.QuadraticMoments
