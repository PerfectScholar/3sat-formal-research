import ResidualChainMatchingLayout
import ResidualChainMatchingView

namespace CanonicalResidual.ChainMatching.Layout

open Cslib.Logic.PL

set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

/-- Reorder the clauses and independently reorder the literals of each clause. -/
def Arranged (f g : CNF Nat) : Prop := ∃ rows, f.Perm rows ∧ List.Forall₂ List.Perm rows g

theorem row_forward {f g : CNF Nat} (rel : Arranged f g) {r : Clause Nat} (used : r ∈ f) :
    ∃ s ∈ g, r.Perm s := by
  obtain ⟨rows,perm,each⟩ := rel
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (perm.mem_iff.mp used)
  have hj : i < g.length := each.length_eq ▸ hi
  exact ⟨g[i],List.getElem_mem hj,each.get hi hj⟩

theorem row_back {f g : CNF Nat} (rel : Arranged f g) {s : Clause Nat} (used : s ∈ g) :
    ∃ r ∈ f, r.Perm s := by
  obtain ⟨rows,perm,each⟩ := rel
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp used
  have hj : i < rows.length := each.length_eq.symm ▸ hi
  exact ⟨rows[i],perm.mem_iff.mpr (List.getElem_mem hj),each.get hj hi⟩

theorem flags_arranged {f g : CNF Nat} (rel : Arranged f g) (v : Nat) : v ∈ flags f ↔ v ∈ flags g := by
  rw [flags_exact,flags_exact]
  constructor
  · rintro (⟨b,h⟩ | ⟨r,used,len,touch⟩)
    · obtain ⟨s,seen,perm⟩ := row_forward rel h
      obtain rfl := List.perm_singleton.mp perm.symm
      exact .inl ⟨b,seen⟩
    · obtain ⟨s,seen,perm⟩ := row_forward rel used
      exact .inr ⟨s,seen,perm.length_eq.symm.trans len,perm.mem_iff.mp touch⟩
  · rintro (⟨b,h⟩ | ⟨s,used,len,touch⟩)
    · obtain ⟨r,seen,perm⟩ := row_back rel h
      obtain rfl := List.perm_singleton.mp perm
      exact .inl ⟨b,seen⟩
    · obtain ⟨r,seen,perm⟩ := row_back rel used
      exact .inr ⟨r,seen,perm.length_eq.trans len,perm.mem_iff.mpr touch⟩

private theorem readEdge_short {r : Clause Nat} (short : r.length ≠ 3) : readEdge r = none := by
  cases h : readEdge r with
  | none => rfl
  | some e => exact (short ((readEdge_exact ..).mp h ▸ rfl)).elim

private theorem unit_orient (ns : List Nat) (b : Bool) (r : Clause Nat) : readUnit b (orient ns r) = readUnit b r := by
  by_cases size : r.length = 3
  · simp only [orient,size,beq_self_eq_true,Bool.true_and]
    split
    · cases h : readUnit b r with
      | none => simp [ordered,readUnit]
      | some v => simp [(readUnit_exact ..).mp h] at size
    · rfl
  · rw [orient_short ns size]

private theorem pick_readUnit {r s : Clause Nat} (perm : r.Perm s) (b : Bool) : readUnit b r = readUnit b s := by
  cases left : readUnit b r with
  | some v =>
    have eq : r = [(v,b)] := (readUnit_exact ..).mp left
    have same := List.perm_singleton.mp (eq ▸ perm.symm)
    exact ((readUnit_exact ..).mpr same).symm
  | none =>
    apply Eq.symm
    cases right : readUnit b s with
    | none => rfl
    | some v =>
      have eq : s = [(v,b)] := (readUnit_exact ..).mp right
      have yes := (readUnit_exact b r v).mpr (List.perm_singleton.mp (eq ▸ perm))
      rw [left] at yes
      contradiction

private theorem perm_pair {α : Type} {s : List α} {x y : α} (p : s.Perm [x,y]) : s = [x,y] ∨ s = [y,x] := by
  have size : s.length = 2 := p.length_eq
  match s, size with
  | [a,b],_ =>
    have choice := p.mem_iff.mp (show a ∈ [a,b] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at choice
    rcases choice with rfl | rfl
    · exact .inl (by have same := List.perm_singleton.mp (List.Perm.cons_inv p); simp [same])
    · have swap_ : ([x,a] : List α).Perm [a,x] := List.Perm.swap ..
      exact .inr (by have same := List.perm_singleton.mp (List.Perm.cons_inv (p.trans swap_)); simp [same])

private theorem clash_layout {f g : CNF Nat} (rel : Arranged f g) (x y : Nat) : clash (layout f) x y = clash g x y := by
  have both (a b : Nat) : [(a,false),(b,false)] ∈ layout f → clash g a b = true := by
    intro used
    obtain ⟨r,hr,equal⟩ := List.mem_map.mp used
    have length : r.length = 2 := by
      change (if (r.length == 3 && sameLits r (ordered (flags f) r)) = true
        then ordered (flags f) r else r) = [(a,false),(b,false)] at equal
      split at equal
      · have impossible := congrArg List.length equal
        simp [ordered] at impossible
      · exact congrArg List.length equal
    have before : r = [(a,false),(b,false)] := (orient_short _ (by omega)).symm.trans equal
    obtain ⟨s,hs,perm⟩ := row_forward rel hr
    rcases perm_pair (before ▸ perm.symm) with h | h
    · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr (h ▸ hs)))
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (h ▸ hs)))
  have back (a b : Nat) : [(a,false),(b,false)] ∈ g → clash (layout f) a b = true := by
    intro used
    obtain ⟨r,hr,perm⟩ := row_back rel used
    have len : r.length = 2 := perm.length_eq
    have row : r ∈ layout f := List.mem_map.mpr ⟨r,hr,orient_short _ (by omega)⟩
    rcases perm_pair perm with same | same
    · exact Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr (same ▸ row)))
    · exact Bool.or_eq_true_iff.mpr (.inr (List.contains_iff_mem.mpr (same ▸ row)))
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with one | two
    · exact both x y (List.contains_iff_mem.mp one)
    · simpa [clash,Bool.or_comm] using both y x (List.contains_iff_mem.mp two)
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with one | two
    · exact back x y (List.contains_iff_mem.mp one)
    · simpa [clash,Bool.or_comm] using back y x (List.contains_iff_mem.mp two)

private theorem filterMap_eq {A : Type} {f g : CNF Nat} {read₁ read₂ : Clause Nat → Option A}
    (each : List.Forall₂ List.Perm f g)
    (agrees : ∀ r ∈ f, ∀ s ∈ g,r.Perm s → read₁ r = read₂ s) : f.filterMap read₁ = g.filterMap read₂ := by
  induction each with
  | nil => rfl
  | @cons r s a b perm _ ih =>
    simp only [List.filterMap_cons,agrees r List.mem_cons_self s List.mem_cons_self perm]
    rw [ih (fun x hx y hy h => agrees x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) h)]

theorem view_of_arrangement {f g : CNF Nat} (rel : Arranged f g)
    (triples : ∀ r ∈ g,r.length = 3 → ∃ e, r = sourceClause e)
    (roles : ∀ e,sourceClause e ∈ g → e.2.2 ∈ flags g ∧ e.2.1 ∉ flags g) : SameView (layout f) g := by
  have named := flags_arranged rel
  have collisions := clash_layout rel
  obtain ⟨rows,perm,each⟩ := rel
  let canon := rows.map (orient (flags f))
  have layoutPerm : (layout f).Perm canon := perm.map _
  have edges : (network canon).1 = (network g).1 := by
    simp only [canon,network,List.filterMap_map,Function.comp_def]
    apply filterMap_eq each
    intro r _ s hs same
    by_cases size : s.length = 3
    · obtain ⟨e,rfl⟩ := triples s hs size
      obtain ⟨flag,ticket⟩ := roles e hs
      rw [orient_edge same ((named _).mpr flag) (fun h => ticket ((named _).mp h))]
    · have other : r.length ≠ 3 := fun eq => size (same.length_eq.symm.trans eq)
      rw [orient_short _ other,readEdge_short other,readEdge_short size]
  have ends (b : Bool) : canon.filterMap (readUnit b) = g.filterMap (readUnit b) := by
    simp only [canon,List.filterMap_map,Function.comp_def]
    exact filterMap_eq each (fun r _ s _ same => (unit_orient (flags f) b r).trans (pick_readUnit same b))
  refine ⟨?_,?_,?_,collisions⟩
  · exact edges ▸ layoutPerm.filterMap readEdge
  · change ((layout f).filterMap (readUnit false)).Perm (g.filterMap (readUnit false))
    rw [← ends false]
    exact layoutPerm.filterMap (readUnit false)
  · change ((layout f).filterMap (readUnit true)).Perm (g.filterMap (readUnit true))
    rw [← ends true]
    exact layoutPerm.filterMap (readUnit true)

end CanonicalResidual.ChainMatching.Layout
