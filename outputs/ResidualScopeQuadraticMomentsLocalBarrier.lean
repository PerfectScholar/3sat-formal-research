import ResidualScopeQuadraticMomentsBarrier
import Mathlib.Data.Fin.VecNotation

/-! A common point of the full quadratic affine hulls of the one- and two-edge blocks. -/
namespace CanonicalResidual.NAE.QuadraticMoments

def LocalMoments (block : Hypergraph) : Prop :=
  ∃ samples : List (Nat → Bool), samples.length % 2 = 1 ∧
    (∀ a ∈ samples, Coloring block a) ∧
    (∀ x ∈ block.biUnion id, ∀ y ∈ block.biUnion id,
      ((samples.map fun a => a x && a y).sum) = formalMoments (pair x y))

private def Certificate (n : Nat) (pattern : Finset (Finset (Fin n))) (rows : List Nat) : Prop :=
  rows.length % 2 = 1 ∧
    (∀ w ∈ rows, ∀ e ∈ pattern,
      (∃ x ∈ e, w.testBit x.val = true) ∧ (∃ y ∈ e, w.testBit y.val = false)) ∧
    ∀ x y : Fin n, ((rows.map fun w => w.testBit x.val && w.testBit y.val).sum) = decide (x ≠ y)

def onePattern : Finset (Finset (Fin 3)) := {{0,1,2}}
def sharedPattern : Finset (Finset (Fin 5)) := {{0,1,2},{0,3,4}}
def separatePattern : Finset (Finset (Fin 6)) := {{0,1,2},{3,4,5}}

private theorem one_certificate : Certificate 3 onePattern [3,5,6] := by
  unfold Certificate onePattern
  decide +kernel

private theorem shared_certificate : Certificate 5 sharedPattern [3,5,9,17,30] := by
  unfold Certificate sharedPattern
  decide +kernel

private theorem separate_certificate :
    Certificate 6 separatePattern [9,11,13,14,18,19,25,26,28,35,36,41,49] := by
  unfold Certificate separatePattern
  decide +kernel

private theorem relabel {n : Nat} [Nonempty (Fin n)] {pattern : Finset (Finset (Fin n))}
    {rows : List Nat} (witness : Certificate n pattern rows) (name : Fin n → Nat)
    (inject : Function.Injective name) :
    LocalMoments (pattern.image (fun e => e.image name)) := by
  classical
  let code := Function.invFun name
  have code_name : Function.LeftInverse code name := Function.leftInverse_invFun inject
  refine ⟨rows.map (fun w v => w.testBit (code v).val),by simpa using witness.1,?_,?_⟩
  · intro a ha e he
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨x,hx,on⟩,⟨y,hy,off⟩⟩ := witness.2.1 w hw p hp
    exact ⟨name x,Finset.mem_image_of_mem _ hx,name y,Finset.mem_image_of_mem _ hy,
      by change w.testBit (code (name x)).val = true; rw [code_name x]; exact on,
      by change w.testBit (code (name y)).val = false; rw [code_name y]; exact off⟩
  · have range {v : Nat} (used : v ∈ (pattern.image (fun e => e.image name)).biUnion id) :
        ∃ i, name i = v := by
      obtain ⟨e,he,hv⟩ := Finset.mem_biUnion.mp used
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hv
      exact ⟨i,eq⟩
    intro x hx y hy
    obtain ⟨i,rfl⟩ := range hx
    obtain ⟨j,rfl⟩ := range hy
    simp only [List.map_map,Function.comp_def,formalMoments_pair,code_name i,code_name j,
      show (name i ≠ name j) = (i ≠ j) from propext (not_congr inject.eq_iff)]
    exact witness.2.2 i j

private theorem one_block {e : Finset Nat} (size : e.card = 3) (P : Hypergraph → Prop)
    (known : ∀ name : Fin 3 → Nat, Function.Injective name → P (onePattern.image (Finset.image name))) :
    P {e} := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp size
  let name : Fin 3 → Nat := ![x,y,z]
  have inject : Function.Injective name := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [name,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  simpa [onePattern,name] using known name inject

private theorem separate_block {e f : Finset Nat} (eSize : e.card = 3) (fSize : f.card = 3)
    (disjoint : Disjoint e f) (P : Hypergraph → Prop)
    (known : ∀ name : Fin 6 → Nat, Function.Injective name → P (separatePattern.image (Finset.image name))) :
    P {e,f} := by
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp eSize
  obtain ⟨p,q,r,pq,pr,qr,rfl⟩ := Finset.card_eq_three.mp fSize
  have cross {a b : Nat} (inL : a ∈ ({x,y,z} : Finset Nat)) (inR : b ∈ ({p,q,r} : Finset Nat)) :
      a ≠ b := by
    rintro rfl
    exact Finset.disjoint_left.mp disjoint inL inR
  have xp := cross (a := x) (b := p) (by simp) (by simp)
  have xq := cross (a := x) (b := q) (by simp) (by simp)
  have xr := cross (a := x) (b := r) (by simp) (by simp)
  have yp := cross (a := y) (b := p) (by simp) (by simp)
  have yq := cross (a := y) (b := q) (by simp) (by simp)
  have yr := cross (a := y) (b := r) (by simp) (by simp)
  have zp := cross (a := z) (b := p) (by simp) (by simp)
  have zq := cross (a := z) (b := q) (by simp) (by simp)
  have zr := cross (a := z) (b := r) (by simp) (by simp)
  let name : Fin 6 → Nat := ![x,y,z,p,q,r]
  have inject : Function.Injective name := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [name] at eq
    all_goals first | rfl | (exfalso; solve_by_elim [Ne.symm])
  simpa [separatePattern,name] using known name inject

private theorem singleton_inter {e f : Finset Nat} {v : Nat} (eSize : e.card = 3) (fSize : f.card = 3)
    (shared : e ∩ f = {v}) (P : Hypergraph → Prop)
    (known : ∀ name : Fin 5 → Nat, Function.Injective name → P (sharedPattern.image (Finset.image name))) :
    P {e,f} := by
  have both : v ∈ e ∧ v ∈ f := Finset.mem_inter.mp (by rw [shared]; simp)
  have eRest : (e.erase v).card = 2 := by rw [Finset.card_erase_of_mem both.1,eSize]
  have fRest : (f.erase v).card = 2 := by rw [Finset.card_erase_of_mem both.2,fSize]
  obtain ⟨x,y,xy,ex⟩ := Finset.card_eq_two.mp eRest
  obtain ⟨p,q,pq,fx⟩ := Finset.card_eq_two.mp fRest
  have es : e = {v,x,y} := by rw [← Finset.insert_erase both.1,ex]
  have fs : f = {v,p,q} := by rw [← Finset.insert_erase both.2,fx]
  have vx : v ≠ x := Ne.symm (Finset.mem_erase.mp (show x ∈ e.erase v by simp [ex])).1
  have vy : v ≠ y := Ne.symm (Finset.mem_erase.mp (show y ∈ e.erase v by simp [ex])).1
  have vp : v ≠ p := Ne.symm (Finset.mem_erase.mp (show p ∈ f.erase v by simp [fx])).1
  have vq : v ≠ q := Ne.symm (Finset.mem_erase.mp (show q ∈ f.erase v by simp [fx])).1
  have cross {a b : Nat} (inL : a ∈ ({x,y} : Finset Nat)) (inR : b ∈ ({p,q} : Finset Nat)) :
      a ≠ b := by
    rintro rfl
    have common : a ∈ e ∩ f := Finset.mem_inter.mpr
      ⟨Finset.mem_of_mem_erase (ex.symm ▸ inL),Finset.mem_of_mem_erase (fx.symm ▸ inR)⟩
    rw [shared] at common
    exact (Finset.mem_erase.mp (ex.symm ▸ inL)).1 (Finset.mem_singleton.mp common)
  have xp := cross (a := x) (b := p) (by simp) (by simp)
  have xq := cross (a := x) (b := q) (by simp) (by simp)
  have yp := cross (a := y) (b := p) (by simp) (by simp)
  have yq := cross (a := y) (b := q) (by simp) (by simp)
  let name : Fin 5 → Nat := ![v,x,y,p,q]
  have inject : Function.Injective name := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [name] at eq
    all_goals first | rfl | (exfalso; solve_by_elim [Ne.symm])
  simpa [sharedPattern,name,es,fs] using known name inject

theorem local_block_cases {edges block : Hypergraph} (uniform : ThreeUniform edges)
    (expands : LargeUnions edges 2) (sub : block ⊆ edges) (small : block.card ≤ 2) (P : Hypergraph → Prop)
    (empty : P ∅)
    (oneModel : ∀ name : Fin 3 → Nat, Function.Injective name → P (onePattern.image (Finset.image name)))
    (sharedModel : ∀ name : Fin 5 → Nat, Function.Injective name → P (sharedPattern.image (Finset.image name)))
    (separateModel : ∀ name : Fin 6 → Nat, Function.Injective name → P (separatePattern.image (Finset.image name))) :
    P block := by
  classical
  rcases Nat.lt_or_ge 0 block.card with live | no
  · by_cases one : block.card = 1
    · obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp one
      exact one_block (uniform e (sub (by simp))) P oneModel
    · have two : block.card = 2 := by omega
      obtain ⟨e,f,ne,rfl⟩ := Finset.card_eq_two.mp two
      have he : e ∈ edges := sub (by simp)
      have hf : f ∈ edges := sub (by simp)
      by_cases disjoint : Disjoint e f
      · exact separate_block (uniform e he) (uniform f hf) disjoint P separateModel
      · have atMost := pair_overlap_of_expand uniform expands (by decide : 2 ≤ 2) he hf ne
        have positive : 0 < (e ∩ f).card := by
          apply Finset.card_pos.mpr
          by_contra! none
          exact disjoint (Finset.disjoint_iff_inter_eq_empty.mpr none)
        obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (show (e ∩ f).card = 1 by omega)
        exact singleton_inter (uniform e he) (uniform f hf) eq P sharedModel
  · obtain rfl : block = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero no)
    exact empty

theorem local_quadratic_hull {edges block : Hypergraph} (uniform : ThreeUniform edges)
    (expands : LargeUnions edges 2) (sub : block ⊆ edges) (small : block.card ≤ 2) :
    LocalMoments block := by
  apply local_block_cases uniform expands sub small LocalMoments
  · exact ⟨[fun _ => false],by simp,by simp [Coloring],by simp⟩
  · exact relabel one_certificate
  · exact relabel shared_certificate
  · exact relabel separate_certificate

theorem sparse_common_quadratic_hull : ∃ edges : Hypergraph, ThreeUniform edges ∧
    (¬ ∃ a, Coloring edges a) ∧
    (∀ block ⊆ edges, block.card ≤ 2 → LocalMoments block) ∧
    attempt (encode edges) = none ∧ ScopeAffineFeedback.attempt (encode edges) = none := by
  obtain ⟨es,uniform,expands,bad⟩ := SparseConstruction.exists_expanding_uncolorable 4
  have pairExpand : LargeUnions es 2 := fun t h l s => expands t h l (s.trans (by decide))
  obtain ⟨fixed,live⟩ := ScopeAffineFeedback.expanded_nae_fixed uniform expands
  have legacy : ScopeAffineFeedback.rejectEarly (ScopeConsistency.tables (encode es)) = false := by
    rw [ScopeAffineFeedback.rejectEarly_exact,ScopeAffineFeedback.reject,ScopeAffineFeedback.close,
      Function.iterate_fixed fixed]
    exact live
  exact ⟨es,uniform,bad,fun block h s => local_quadratic_hull uniform pairExpand h s,
    pure_attempt_declines uniform,by simp [ScopeAffineFeedback.attempt,legacy]⟩

end CanonicalResidual.NAE.QuadraticMoments
