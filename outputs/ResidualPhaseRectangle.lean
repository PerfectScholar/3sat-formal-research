import ResidualCofactorBlockNative
import ResidualPairProjectionSharing

/-! Separate a represented phase set when its two projections form a full product. -/
namespace CanonicalResidual.PhaseJoin.Rectangle

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

abbrev Cut := Factor × List Nat
abbrev Pair := CNF Nat × CNF Nat

def rows (f : Factor) : CNF Nat := f.1 ++ f.2.flatten
def scope (f : Factor) : List Nat := (rows f).distinctVars

theorem mem_scope {f : Factor} {v : Nat} : v ∈ scope f ↔ v ∈ Bucket.factorNames f := by
  simp [scope,rows,Bucket.factorNames,CNF.mem_distinctVars,CNF.vars,List.flatten_append,
    List.map_append,List.mem_flatMap,List.mem_flatten,List.mem_map]
  constructor
  · rintro (h | ⟨g,r,⟨hg,hr⟩,ok⟩)
    · exact .inl h
    · exact .inr ⟨g,hg,r,hr,ok⟩
  · rintro (h | ⟨g,hg,r,hr,ok⟩)
    · exact .inl h
    · exact .inr ⟨g,r,⟨hg,hr⟩,ok⟩

def slice (bs : List Nat) (f : CNF Nat) : Pair :=
  (TwoTerminal.localRows f bs,TwoTerminal.outsideRows f bs)

def pairs (p : Cut) : List Pair := p.1.2.map (slice p.2)

def lefts (ps : List Pair) : List (CNF Nat) := (ps.map Prod.fst).dedup
def rights (ps : List Pair) : List (CNF Nat) := (ps.map Prod.snd).dedup

theorem mem_lefts {ps : List Pair} {f : CNF Nat} : f ∈ lefts ps ↔ ∃ p ∈ ps, p.1 = f := by
  rw [lefts,List.mem_dedup,List.mem_map]

theorem mem_rights {ps : List Pair} {f : CNF Nat} : f ∈ rights ps ↔ ∃ p ∈ ps, p.2 = f := by
  rw [rights,List.mem_dedup,List.mem_map]

def isRectangle (ps : List Pair) : Bool := ps.all fun p => ps.all fun q => ps.contains (p.1,q.2)

theorem rejoin {ps : List Pair} (ok : isRectangle ps = true) {p q : Pair} (left : p ∈ ps) (right : q ∈ ps) :
    (p.1,q.2) ∈ ps := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp ok p left) q right)

def parts (p : Cut) : Factor × Factor :=
  let base := slice p.2 p.1.1
  let ps := pairs p
  ((base.1,lefts ps),(base.2,rights ps))

private theorem slice_eval (bs : List Nat) (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = ((slice bs f).1.eval a && (slice bs f).2.eval a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true]
  exact PairProjection.eval_filter_split f (TwoTerminal.touches bs) a

theorem parts_exact {p : Cut} (ok : isRectangle (pairs p) = true) (a : Nat → Bool) :
    (evalFactor (parts p).1 a && evalFactor (parts p).2 a) = evalFactor p.1 a := by
  have base := slice_eval p.2 p.1.1 a
  have split : (pairs p).any (fun q => q.1.eval a && q.2.eval a) = p.1.2.any (fun f => f.eval a) := by
    rw [pairs,List.any_map]
    apply congrArg (p.1.2.any)
    funext f
    exact (slice_eval p.2 f a).symm
  have casesEq : ((lefts (pairs p)).any (·.eval a) && (rights (pairs p)).any (·.eval a)) =
      (pairs p).any (fun q => q.1.eval a && q.2.eval a) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,List.any_eq_true]
    constructor
    · rintro ⟨⟨left,hl,goodL⟩,⟨right,hr,goodR⟩⟩
      obtain ⟨x,hx,lx⟩ := mem_lefts.mp hl
      obtain ⟨y,hy,ry⟩ := mem_rights.mp hr
      exact ⟨(x.1,y.2),rejoin ok hx hy,lx.symm ▸ goodL,ry.symm ▸ goodR⟩
    · rintro ⟨x,hx,l,r⟩
      exact ⟨⟨x.1,mem_lefts.mpr ⟨x,hx,rfl⟩,l⟩,⟨x.2,mem_rights.mpr ⟨x,hx,rfl⟩,r⟩⟩
  simp only [evalFactor,parts]
  rw [base,← split,← casesEq]
  cases (slice p.2 p.1.1).1.eval a <;> cases (slice p.2 p.1.1).2.eval a <;> simp

theorem parts_rows (p : Cut) : rows (parts p).1 ⊆ rows p.1 ∧ rows (parts p).2 ⊆ rows p.1 := by
  constructor
  · intro r seen
    rcases List.mem_append.mp seen with header | phase
    · exact List.mem_append_left _ (TwoTerminal.mem_local.mp header).1
    · obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp phase
      obtain ⟨q,hq,rfl⟩ := mem_lefts.mp hg
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨f,hf,(TwoTerminal.mem_local.mp hr).1⟩)
  · intro r seen
    rcases List.mem_append.mp seen with header | phase
    · exact List.mem_append_left _ (TwoTerminal.mem_outside.mp header).1
    · obtain ⟨g,hg,hr⟩ := List.mem_flatten.mp phase
      obtain ⟨q,hq,rfl⟩ := mem_rights.mp hg
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hq
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨f,hf,(TwoTerminal.mem_outside.mp hr).1⟩)

theorem parts_scope (p : Cut) : scope (parts p).1 ⊆ scope p.1 ∧ scope (parts p).2 ⊆ scope p.1 := by
  have lift {f g : Factor} (h : rows f ⊆ rows g) : scope f ⊆ scope g := by
    intro v seen
    obtain ⟨r,hr,bit,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp seen)
    exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,h hr,bit,hl⟩)
  exact ⟨lift (parts_rows p).1,lift (parts_rows p).2⟩

def admissible (p : Cut) : Bool :=
  let out := parts p
  let l := (scope out.1).length
  let r := (scope out.2).length
  isRectangle (pairs p) && (decide (0 < l) && decide (0 < r) && decide (l+r ≤ (scope p.1).length))

theorem admissible_shape {p : Cut} (ok : admissible p = true) :
    isRectangle (pairs p) = true ∧ 0 < (scope (parts p).1).length ∧ 0 < (scope (parts p).2).length ∧
    (scope (parts p).1).length + (scope (parts p).2).length ≤ (scope p.1).length := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2.1.1,ok.2.1.2,ok.2.2⟩

private theorem payload_mono {u v : List Nat} (sub : u.Sublist v) : u.sum ≤ v.sum := by
  induction sub with
  | slnil => exact le_rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega

private def payload (fs : List (CNF Nat)) : Nat := (fs.map fun f => (encCNF f).length).sum

private theorem phase_length (fs : List (CNF Nat)) : (encList encCNF fs).length = 2 * payload fs + fs.length := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    simp only [encList_cons,List.length_append,length_frame,payload,List.map_cons,List.sum_cons,List.length_cons]
    simp only [payload] at ih
    omega

private theorem filter_bits {α : Type} (enc : α ↪ List Bool) (test : α → Bool) (xs : List α) :
    (encList enc (xs.filter test)).length + (encList enc (xs.filter fun x => !test x)).length =
      (encList enc xs).length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases h : test x <;> simp [h,encList_cons,length_frame] <;> omega

theorem slice_bits (bs : List Nat) (f : CNF Nat) :
    (encCNF (slice bs f).1).length + (encCNF (slice bs f).2).length = (encCNF f).length :=
  filter_bits BatchBinary.encRow (TwoTerminal.touches bs) f

private theorem payload_slices (bs : List Nat) (fs : List (CNF Nat)) :
    payload (fs.map fun f => (slice bs f).1) + payload (fs.map fun f => (slice bs f).2) = payload fs := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    have here := slice_bits bs f
    simp only [payload,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem branch_sum {ps : List Pair} (ok : isRectangle ps = true) :
    (lefts ps).length + (rights ps).length ≤ ps.length + 1 := by
  have uniqueL : (lefts ps).Nodup := List.nodup_dedup _
  have uniqueR : (rights ps).Nodup := List.nodup_dedup _
  have sub : (lefts ps).toFinset ×ˢ (rights ps).toFinset ⊆ ps.toFinset := by
    rintro ⟨l,r⟩ h
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp h
    obtain ⟨p,hp,rfl⟩ := mem_lefts.mp (List.mem_toFinset.mp hl)
    obtain ⟨q,hq,rfl⟩ := mem_rights.mp (List.mem_toFinset.mp hr)
    exact List.mem_toFinset.mpr (rejoin ok hp hq)
  have count := (Finset.card_le_card sub).trans (List.toFinset_card_le ps)
  rw [Finset.card_product,List.toFinset_card_of_nodup uniqueL,List.toFinset_card_of_nodup uniqueR] at count
  cases ps with
  | nil => decide
  | cons p tail =>
    have lp : 0 < (lefts (p::tail)).length := List.length_pos_of_mem (mem_lefts.mpr ⟨p,List.mem_cons_self,rfl⟩)
    have rp : 0 < (rights (p::tail)).length := List.length_pos_of_mem (mem_rights.mpr ⟨p,List.mem_cons_self,rfl⟩)
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt lp)
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt rp)
    rw [hl,hr] at count ⊢
    simp only [Nat.succ_mul,Nat.mul_succ] at count
    omega

theorem parts_size {p : Cut} (ok : isRectangle (pairs p) = true) :
    (encNetwork [(parts p).1,(parts p).2]).length ≤ (encNetwork [p.1]).length + 5 := by
  have shape := branch_sum ok
  have bases := slice_bits p.2 p.1.1
  have source : payload ((pairs p).map Prod.fst) + payload ((pairs p).map Prod.snd) = payload p.1.2 := by
    simp only [pairs,List.map_map]
    exact payload_slices p.2 p.1.2
  have l := payload_mono ((List.dedup_sublist ((pairs p).map Prod.fst)).map
    (fun f => (encCNF f).length))
  have r := payload_mono ((List.dedup_sublist ((pairs p).map Prod.snd)).map
    (fun f => (encCNF f).length))
  have contentL : payload (lefts (pairs p)) ≤ payload ((pairs p).map Prod.fst) := l
  have contentR : payload (rights (pairs p)) ≤ payload ((pairs p).map Prod.snd) := r
  have sizeL := phase_length (lefts (pairs p))
  have sizeR := phase_length (rights (pairs p))
  have input := phase_length p.1.2
  have lengthPairs : (pairs p).length = p.1.2.length := by simp [pairs]
  simp only [encNetwork,encFactor,encList_cons,List.length_append,length_frame,
    encList_nil,List.length_nil,length_encPair]
  change 2*(2*(encCNF (slice p.2 p.1.1).1).length+1+(encList encCNF (lefts (pairs p))).length)+1 +
    (2*(2*(encCNF (slice p.2 p.1.1).2).length+1+(encList encCNF (rights (pairs p))).length)+1 + 0) ≤
    2*(2*(encCNF p.1.1).length+1+(encList encCNF p.1.2).length)+1+0+5
  omega

end CanonicalResidual.PhaseJoin.Rectangle

#print axioms CanonicalResidual.PhaseJoin.Rectangle.parts_exact
#print axioms CanonicalResidual.PhaseJoin.Rectangle.parts_size
