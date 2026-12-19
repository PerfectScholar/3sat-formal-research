import ResidualSemanticSupportPrivateWitnessFusionFamilyFixed

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (Names)

set_option maxHeartbeats 2300000
set_option maxRecDepth 18500

def wire (i j : Nat) : Nat := 5*i+j+1

def codes (i : Nat) : Nat → Names
  | 0 => [0,wire i 0,wire i 1]
  | 1 => [0,wire i 2,wire i 3]
  | 2 => [wire i 0,wire i 2,wire i 4]
  | _ => [wire i 1,wire i 3,wire i 4]

def exponent (n : Nat) : Nat := 5*n+1
def label (n v : Nat) : Nat := 2^(exponent n)+v
def width (n : Nat) : Nat := exponent n+1

def scope (n r : Nat) : Names := (codes (r/4) (r%4)).map (label n)
def scopes (n : Nat) : List Names := (List.range (4*n)).map (scope n)
def input (n : Nat) : CNF Nat := (scopes n).map positive

theorem label_injective (n : Nat) : Function.Injective (label n) := by
  intro a b h
  unfold label at h
  omega

private theorem codes_len (i j : Nat) : (codes i j).length = 3 := by
  cases j with
  | zero => rfl
  | succ p =>
    cases p with
    | zero => rfl
    | succ q => cases q <;> rfl

private theorem codes_unique (i j : Nat) (hk : j < 4) : (codes i j).Nodup := by
  interval_cases j <;> simp [codes,wire]

private theorem codes_range {i j x : Nat} (hj : j < 4) (live : x ∈ codes i j) :
    x = 0 ∨ (5*i < x ∧ x ≤ 5*i+5) := by
  interval_cases j <;> simp [codes,wire] at live <;> omega

private theorem scope_index_unique {i j a b : Nat} (hj : j < 4) (hb : b < 4)
    (eq : codes i j = codes a b) : i = a ∧ j = b := by
  interval_cases j <;> interval_cases b <;> simp [codes,wire] at eq ⊢ <;> omega

private theorem code_linear {i j a b x y : Nat} (hj : j < 4) (hb : b < 4)
    (distinct : i ≠ a ∨ j ≠ b) (xl : x ∈ codes i j) (xr : x ∈ codes a b)
    (yl : y ∈ codes i j) (yr : y ∈ codes a b) : y = x := by
  by_cases same : i = a
  · subst a
    have off : j ≠ b := by tauto
    interval_cases j <;> interval_cases b <;>
      simp [codes,wire] at xl xr yl yr off <;> omega
  · have lx := codes_range hj xl
    have rx := codes_range hb xr
    have ly := codes_range hj yl
    have ry := codes_range hb yr
    omega

private theorem repeat_code {i j v : Nat} (hj : j<4) (h : v ∈ codes i j) :
    ∃ k, k<4 ∧ k≠j ∧ v ∈ codes i k := by
  interval_cases j
  · simp only [codes,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨1,by decide,by decide,by simp [codes]⟩
    · exact ⟨2,by decide,by decide,by simp [codes]⟩
    · exact ⟨3,by decide,by decide,by simp [codes]⟩
  · simp only [codes,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨0,by decide,by decide,by simp [codes]⟩
    · exact ⟨2,by decide,by decide,by simp [codes]⟩
    · exact ⟨3,by decide,by decide,by simp [codes]⟩
  · simp only [codes,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨0,by decide,by decide,by simp [codes]⟩
    · exact ⟨1,by decide,by decide,by simp [codes]⟩
    · exact ⟨3,by decide,by decide,by simp [codes]⟩
  · simp only [codes,List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨0,by decide,by decide,by simp [codes]⟩
    · exact ⟨1,by decide,by decide,by simp [codes]⟩
    · exact ⟨2,by decide,by decide,by simp [codes]⟩

theorem label_width {n v : Nat} (bound : v ≤ 5*n) : (encNat (label n v)).length = width n := by
  rw [encNat_apply,Nat.size_eq_bits_len]
  have spare : v < 2^(exponent n) := by
    have e : v < exponent n := by unfold exponent; omega
    exact e.trans Nat.lt_two_pow_self
  apply Nat.le_antisymm
  · apply Nat.size_le.mpr
    unfold width label
    rw [pow_succ]
    omega
  · unfold width
    exact Nat.succ_le_of_lt (Nat.lt_size.mpr (Nat.le_add_right ..))

theorem scope_nodup (n r : Nat) : (scope n r).Nodup :=
  (codes_unique (r/4) (r%4) (by omega)).map (label_injective n)

theorem scope_len (n r : Nat) : (scope n r).length = 3 := by
  rw [scope,List.length_map,codes_len]

theorem scope_uniform {n r : Nat} (hr : r < 4*n) : uniform (width n) (scope n r) := by
  intro v hv
  obtain ⟨j,inCodes,rfl⟩ := List.mem_map.mp hv
  have range := codes_range (by omega : r%4<4) inCodes
  exact label_width (by omega)

private theorem scope_injective (n : Nat) : Function.Injective (scope n) := by
  intro x y h
  have eq : codes (x/4) (x%4) = codes (y/4) (y%4) := List.map_injective_iff.mpr (label_injective n) h
  obtain ⟨l,r⟩ := scope_index_unique (by omega : x%4<4) (by omega : y%4<4) eq
  omega

theorem mem_scope_label {n r v : Nat} :
    label n v ∈ scope n r ↔ v ∈ codes (r/4) (r%4) := by
  constructor
  · intro observed
    obtain ⟨u,live,eq⟩ := List.mem_map.mp observed
    exact label_injective n eq ▸ live
  · intro live
    exact List.mem_map.mpr ⟨v,live,rfl⟩

theorem shape (n : Nat) : LinearTriples (scopes n) (width n) := by
  refine ⟨List.nodup_range.map (scope_injective n),?_,?_,?_⟩
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact ⟨scope_len n r,scope_nodup n r,scope_uniform (List.mem_range.mp hr)⟩
  · intro s hs t ht ne u ul ur v vl vr
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ul
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp vl
    have apart : r/4 ≠ q/4 ∨ r%4 ≠ q%4 := by
      have different : r ≠ q := fun same => ne (congrArg (scope n) same)
      omega
    exact congrArg (label n) (code_linear (by omega : r%4<4) (by omega : q%4<4)
      apart hx (mem_scope_label.mp ur) hy (mem_scope_label.mp vr))
  · intro s hs v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    have size := List.mem_range.mp hr
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    obtain ⟨k,small,off,old⟩ := repeat_code (by omega : r%4<4) hw
    let r' := 4*(r/4)+k
    have range : r' < 4*n := by unfold r'; omega
    have distinct : r' ≠ r := by unfold r'; omega
    refine ⟨scope n r',List.mem_map.mpr ⟨r',List.mem_range.mpr range,rfl⟩,
      fun eq => distinct (scope_injective n eq),mem_scope_label.mpr ?_⟩
    have i : r'/4 = r/4 := by unfold r'; omega
    have j : r'%4 = k := by unfold r'; omega
    rwa [i,j]

theorem input_width (n : Nat) : ∀ c ∈ input n,c.length = 3 := by
  intro c h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  simpa [positive] using ((shape n).shape s hs).1

theorem input_model (n : Nat) : (input n).eval (fun _ => true) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hc
  have live : s ≠ [] := by
    intro e
    have size := ((shape n).shape s hs).1
    simp [e] at size
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ live
  exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,true),List.mem_map.mpr ⟨v,hv,rfl⟩,rfl⟩

def Shares (s t : Names) : Prop := ∃ v ∈ s,v ∈ t

private theorem codes_anchor (i j : Nat) (range : j<4) : Shares (codes i j) (codes i 0) := by
  interval_cases j
  · exact ⟨0,by simp [codes],by simp [codes]⟩
  · exact ⟨0,by simp [codes],by simp [codes]⟩
  · exact ⟨wire i 0,by simp [codes],by simp [codes]⟩
  · exact ⟨wire i 1,by simp [codes],by simp [codes]⟩

private theorem meets_anchor (n r : Nat) : Shares (scope n r) (scope n (4*(r/4))) := by
  have i : (4*(r/4))/4 = r/4 := by omega
  have j : (4*(r/4))%4 = 0 := by omega
  obtain ⟨x,hx,hy⟩ := codes_anchor (r/4) (r%4) (by omega)
  exact ⟨label n x,mem_scope_label.mpr hx,mem_scope_label.mpr (by rwa [i,j])⟩

theorem connected {n : Nat} {s t : Names} (hs : s ∈ scopes n) (ht : t ∈ scopes n) :
    ∃ a ∈ scopes n, ∃ b ∈ scopes n, Shares s a ∧ Shares a b ∧ Shares b t := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  have iLt := List.mem_range.mp hi
  have jLt := List.mem_range.mp hj
  let li := 4*(i/4)
  let lj := 4*(j/4)
  have aLive : li ∈ List.range (4*n) := List.mem_range.mpr (by unfold li; omega)
  have bLive : lj ∈ List.range (4*n) := List.mem_range.mpr (by unfold lj; omega)
  refine ⟨scope n li,List.mem_map.mpr ⟨li,aLive,rfl⟩,
    scope n lj,List.mem_map.mpr ⟨lj,bLive,rfl⟩,meets_anchor n i,?_,?_⟩
  · have aKey : li%4 = 0 := by unfold li; omega
    have bKey : lj%4 = 0 := by unfold lj; omega
    exact ⟨label n 0,mem_scope_label.mpr (by simp [aKey,codes]),mem_scope_label.mpr (by simp [bKey,codes])⟩
  · obtain ⟨x,left,right⟩ := meets_anchor n j
    exact ⟨x,right,left⟩

theorem source_fixed (n : Nat) : Sparse.run (Join.fromCNF (input n)) = Join.fromCNF (input n) :=
  positive_board_run (shape n)

theorem source_size (n : Nat) : (encCNF (input n)).length = (4*n)*(24*width n+31) := by
  have clauseSize (s : Names) (live : s ∈ scopes n) :
      (encList (encPair encNat encBool) (positive s)).length = 12*width n+15 := by
    obtain ⟨three,_,uniforms⟩ := (shape n).shape s live
    rw [length_encList]
    change (((s.map fun v => (v,true)).map fun l => 2*(encPair encNat encBool l).length+1)).sum = _
    rw [List.map_map]
    have same : s.map ((fun l : Literal Nat => 2*(encPair encNat encBool l).length+1) ∘ (·,true)) =
        s.map (fun _ => 4*width n+5) := by
      apply List.map_congr_left
      intro v hv
      simp only [Function.comp_apply,length_encPair,uniforms v hv,encBool_apply,List.length_singleton]
      omega
    rw [same,List.map_const',List.sum_replicate,three]
    change 3*(4*width n+5) = _
    omega
  change (encList (encList (encPair encNat encBool)) ((scopes n).map positive)).length = _
  rw [length_encList,List.map_map]
  have same : (scopes n).map ((fun c => 2*(encList (encPair encNat encBool) c).length+1) ∘ positive) =
      (scopes n).map (fun _ => 24*width n+31) := by
    apply List.map_congr_left
    intro s hs
    simp only [Function.comp_apply,clauseSize s hs]
    omega
  rw [same,List.map_const',List.sum_replicate]
  simp [scopes]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family
