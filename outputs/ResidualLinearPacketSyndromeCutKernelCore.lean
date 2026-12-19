import ResidualLinearPacketSyndromeClosureNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome

def PositiveMenus (ms : Menus) : Prop := ∀ m ∈ ms, m.1.2 = true ∧ m.2.2 = true

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome

/-! Track the kernel of a syndrome column family as the edge labels induced by vertex potentials. -/
namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel

open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome (Bits Options span own_span)
open _root_.BooleanWitnessAlgebra.Conditional.Syndrome.SpanQuotient
open CanonicalResidual.PhaseJoin.AffineRows (Equations coefficient_mem)
open scoped BigOperators

set_option maxHeartbeats 2600000

def total {m : Nat} (edges : List Edge) (cols : Edge → BitString m) (label : Labels) : BitString m :=
  (edges.map (fun e => label e • cols e)).sum

def Presents {m : Nat} (edges : List Edge) (cols : Edge → BitString m) : Prop :=
  ∀ label, total edges cols label = 0 ↔ ∃ p, Realizes edges label p

theorem total_congr {m : Nat} {edges : List Edge} {cols : Edge → BitString m} {a b : Labels}
    (same : ∀ e ∈ edges, a e = b e) : total edges cols a = total edges cols b := by
  unfold total
  rw [List.map_congr_left (fun e he => congrArg (fun x : Bool => x • cols e) (same e he))]

private theorem total_perm {m : Nat} {a b : List Edge} (perm : a.Perm b)
    (cols : Edge → BitString m) (label : Labels) : total a cols label = total b cols label :=
  (perm.map _).sum_eq

private theorem total_append {m : Nat} (a b : List Edge) (cols : Edge → BitString m) (label : Labels) :
    total (a ++ b) cols label = total a cols label + total b cols label := by
  simp [total,List.sum_append]

theorem total_project {m : Nat} (L : BitString m →ₗ[Bool] BitString m) (edges : List Edge)
    (cols : Edge → BitString m) (label : Labels) :
    total edges (fun e => L (cols e)) label = L (total edges cols label) := by
  simp [total,map_list_sum,List.map_map,Function.comp_def]

private theorem total_indices {m : Nat} (edges : List Edge) (cols : Edge → BitString m) (label : Labels) :
    total edges cols label = ∑ i : Fin edges.length, label edges[i.val] • cols edges[i.val] := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map edges
    (fun e => label e • cols e)).symm

theorem lspan_total {m : Nat} {edges : List Edge} (distinct : edges.Nodup)
    (cols : Edge → Bits) (z : BitString m) :
    z ∈ span m (edges.map cols) ↔ ∃ label, total edges (fun e => ofList m (cols e)) label = z := by
  have idx : (Set.range fun i : Fin (edges.map cols).length => ofList m (edges.map cols)[i.val]) =
      (Set.range fun i : Fin edges.length => ofList m (cols edges[i.val])) := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨⟨i.val,by simpa only [List.length_map] using i.isLt⟩,?_⟩
      rw [List.getElem_map]
    · rintro ⟨i,rfl⟩
      refine ⟨⟨i.val,by simpa only [List.length_map] using i.isLt⟩,?_⟩
      rw [List.getElem_map]
  change z ∈ Submodule.span Bool
    (Set.range fun i : Fin (edges.map cols).length => ofList m (edges.map cols)[i.val]) ↔ _
  rw [idx,Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨coef,eq⟩
    classical
    let extend (e : Edge) : Bool := if found : ∃ i : Fin edges.length, edges[i.val] = e
      then coef found.choose else false
    have reads (i : Fin edges.length) : extend edges[i.val] = coef i := by
      have present : ∃ j : Fin edges.length, edges[j.val] = edges[i.val] := ⟨i,rfl⟩
      change (if h : ∃ j : Fin edges.length, edges[j.val] = edges[i.val]
        then coef h.choose else false) = coef i
      rw [dite_eq_left present]
      congr 1
      exact Fin.ext (distinct.getElem_inj_iff.mp present.choose_spec)
    exact ⟨extend,by simpa only [total_indices,reads] using eq⟩
  · rintro ⟨label,eq⟩
    exact ⟨fun i => label edges[i.val],by simpa only [total_indices] using eq⟩

private theorem sum_eq_zero {m : Nat} (x y : BitString m) : x + y = 0 ↔ x = y := by
  have twice (w : BitString m) : w+w=0 := by
    funext i
    change w i + w i = (0 : Bool)
    cases w i <;> rfl
  constructor
  · intro h
    calc
      x = (x+y)+y := by rw [add_assoc,twice,add_zero]
      _ = y := by rw [h,zero_add]
  · rintro rfl
    exact twice _

theorem project_presents {m : Nat} {edges removed kept : List Edge} (distinct : edges.Nodup)
    (split : (removed ++ kept).Perm edges) (cols : Edge → Bits) (pivotCols : Options)
    (sameSpan : span m pivotCols = span m (removed.map cols))
    (old : Presents edges (fun e => ofList m (cols e))) :
    Presents kept (fun e => ofList m (applyProgram m (build m pivotCols) (cols e))) := by
  classical
  let before := fun e => ofList m (cols e)
  let code := build m pivotCols
  have nd := (List.Perm.nodup_iff split).mpr distinct
  have splitND := List.nodup_append.mp nd
  intro label
  have projected : total kept (fun e => ofList m (applyProgram m code (cols e))) label =
      linear m code (total kept before label) := by
    simp only [apply_read,total_project,before]
  rw [projected,build_kernel,sameSpan,lspan_total splitND.1]
  constructor
  · rintro ⟨removedLabel,agrees⟩
    let joined : Labels := fun e => if e ∈ removed then removedLabel e else label e
    have onLeft : ∀ e ∈ removed, joined e = removedLabel e := fun e used => ite_eq_left used
    have onRight : ∀ e ∈ kept, joined e = label e :=
      fun e used => ite_eq_right (fun bad => splitND.2.2 e bad e used rfl)
    have zero : total edges before joined = 0 := by
      rw [← total_perm split, total_append,total_congr onLeft,total_congr onRight]
      exact (sum_eq_zero _ _).mpr agrees
    obtain ⟨p,hp⟩ := (old joined).mp zero
    exact ⟨p,fun e he => (hp e (split.mem_iff.mp (List.mem_append_right _ he))).trans (onRight e he)⟩
  · rintro ⟨p,hp⟩
    let all : Labels := edgeBit p
    have zero := (old all).mpr ⟨p,fun _ _ => rfl⟩
    rw [← total_perm split,total_append,total_congr hp] at zero
    exact ⟨all,(sum_eq_zero _ _).mp zero⟩

private theorem signature_length (rows : Equations) (a : Nat → Bool) :
    (signature rows a).length = rows.length := by simp [signature]

theorem charge_nil_zero (rows : Equations) : ofList rows.length (charge rows []) = 0 := by
  have eq : charge rows [] = List.replicate rows.length false := by
    induction rows with
    | nil => rfl
    | cons r tail ih =>
      have z (vs : List Nat) : (vs.map (XORSAT.coefficient [])).sum = false := by
        induction vs with
        | nil => rfl
        | cons k ks h => simp [XORSAT.coefficient,List.sum_cons,h]
      change (r.vars.map (XORSAT.coefficient [])).sum :: charge tail [] =
        List.replicate (r :: tail).length false
      rw [z,List.length_cons,List.replicate_succ,ih]
  rw [eq]
  funext i
  simp [ofList,Bool.zero_eq_false]

private theorem xor_read {m : Nat} {x y : Bits} (hx : x.length = m) (hy : y.length = m) :
    ofList m (xorWord x y) = ofList m x + ofList m y := by
  funext i
  have w : (xorWord x y).length = m := by simp [xorWord,hx,hy]
  change (xorWord x y).getD i.val false = x.getD i.val false + y.getD i.val false
  rw [List.getD_eq_getElem _ _ (w.symm ▸ i.isLt),List.getD_eq_getElem _ _ (hx.symm ▸ i.isLt),
    List.getD_eq_getElem _ _ (hy.symm ▸ i.isLt)]
  unfold xorWord
  rw [List.getElem_zipWith]

theorem total_charge (rows : Equations) (edges : List Edge) (label : Labels) :
    total edges (fun e => ofList rows.length (charge rows [Fundamental.key e])) label =
      ofList rows.length (charge rows ((edges.filter label).map Fundamental.key)) := by
  induction edges with
  | nil => exact (charge_nil_zero rows).symm
  | cons e edges ih =>
    change label e • ofList rows.length (charge rows [Fundamental.key e]) +
      total edges (fun d => ofList rows.length (charge rows [Fundamental.key d])) label = _
    rw [ih]
    cases bit : label e
    · rw [List.filter_cons,bit]
      simp [← Bool.zero_eq_false]
    · simp only [List.filter_cons,bit,ite_true,List.map_cons,← Bool.one_eq_true,one_smul]
      have parts : Fundamental.key e :: (List.filter label edges).map Fundamental.key =
          [Fundamental.key e] ++ (edges.filter label).map Fundamental.key := rfl
      rw [parts,charge_append]
      exact (xor_read (x := charge rows [Fundamental.key e])
        (y := charge rows ((edges.filter label).map Fundamental.key))
        (signature_length ..) (signature_length ..)).symm

theorem fundamental_presents {edges : List Edge} (distinct : edges.Nodup) :
    let rows := Fundamental.build edges
    Presents edges (fun e => ofList rows.length (charge rows [Fundamental.key e])) := by
  intro rows label
  let keys := (edges.filter label).map Fundamental.key
  let a := XORSAT.coefficient keys
  have nodup : keys.Nodup := (distinct.filter _).map Fundamental.key_injective
  have agree (e : Edge) (used : e ∈ edges) : a (Fundamental.key e) = label e := by
    rw [show a = XORSAT.coefficient keys from rfl,coefficient_mem _ nodup]
    simp [keys,Fundamental.key_injective.eq_iff,used]
  have allFalse (r : PhaseJoin.AffineRows.Eqn) (member : r ∈ rows) : r.rhs = false := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
    rfl
  have signature_exact : ofList rows.length (signature rows a) = 0 ↔ rows.Holds a := by
    rw [funext_iff]
    constructor
    · intro fits r hr
      obtain ⟨i,hi,atRow⟩ := List.mem_iff_getElem.mp hr
      have read := fits ⟨i,hi⟩
      change (rows.map (fun x => (x.vars.map a).sum)).getD i false = false at read
      have inSig : i < (rows.map (fun x => (x.vars.map a).sum)).length := by
        simpa only [List.length_map] using hi
      rw [List.getD_eq_getElem _ _ inSig,List.getElem_map,atRow] at read
      exact read.trans (allFalse r hr).symm
    · intro holds i
      have read := holds _ (List.getElem_mem i.isLt)
      change (rows.map (fun x => (x.vars.map a).sum)).getD i.val false = false
      have inSig : i.val < (rows.map (fun x => (x.vars.map a).sum)).length := by
        simpa only [List.length_map] using i.isLt
      rw [List.getD_eq_getElem _ _ inSig,List.getElem_map]
      exact read.trans (allFalse _ (List.getElem_mem i.isLt))
  rw [total_charge,show charge rows ((edges.filter label).map Fundamental.key) = signature rows a from rfl,
    signature_exact]
  change (Fundamental.build edges).Holds a ↔ _
  rw [Fundamental.build_exact distinct]
  exact exists_congr fun p => ⟨fun h e used => (h e used).trans (agree e used),
    fun h e used => (h e used).trans (agree e used).symm⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel
