import ResidualWidePairMatchingFrameEntry
import ResidualScopeGuardStarLinearNative

/-! Two independent satisfiable groups force a singleton stall. A single
assignment can meet at most one group, leaving the other group's conflict
witness intact. -/
namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame.StallPadding

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open TwoClauseConsequences (wideRows)
open TwoWideBinaryClosure.Cached (Lit)
open DistinctSupports Finset
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.LinearEncoding
  (relabel_linear support_relabel)

set_option maxHeartbeats 2250000

def home (v : Nat) : Nat := 16 * v

def rows (x : Nat) : CNF Nat :=
  [[(x,true),(x+1,true),(x+2,true)],[(x,false),(x+3,true),(x+4,true)],
   [(x,true),(x+5,true),(x+6,true)]]

def padding : CNF Nat := rows 1 ++ rows 8

def pad (f : CNF Nat) : CNF Nat := f.relabel home ++ padding

theorem pad_length (f : CNF Nat) : (pad f).length = f.length + 6 := by
  simp [pad,CNF.relabel,padding,rows]

private theorem home_inj : Function.Injective home := by
  intro a b eq
  simp only [home] at eq
  omega

private theorem padding_linear : HornPair.LinearThree padding := by
  unfold HornPair.LinearThree
  decide +kernel

private theorem padding_names {r : Clause Nat} (hr : r ∈ padding) {v : Nat}
    (seen : v ∈ support r) : 0 < v ∧ v < 16 := by
  have checked : padding.all (fun r => r.all fun l => decide (0 < l.1 ∧ l.1 < 16)) = true := by
    decide +kernel
  obtain ⟨l,hl,rfl⟩ := support_mem.mp seen
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r hr) l hl)

private theorem across {f : CNF Nat} {r s : Clause Nat} (hr : r ∈ f.relabel home)
    (hs : s ∈ padding) : (support r ∩ support s).card ≤ 1 := by
  have empty : support r ∩ support s = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v shared
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨inSource,inPad⟩ := Finset.mem_inter.mp shared
    rw [support_relabel] at inSource
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp inSource
    have interval := padding_names hs inPad
    simp only [home] at interval
    omega
  simp [empty]

theorem pad_linear {f : CNF Nat} (linear : HornPair.LinearThree f) : HornPair.LinearThree (pad f) := by
  have main := relabel_linear linear home_inj
  constructor
  · intro r used
    exact (List.mem_append.mp used).elim (main.1 r) (padding_linear.1 r)
  · intro r hr s hs apart
    rcases List.mem_append.mp hr with hr | hr <;> rcases List.mem_append.mp hs with hs | hs
    · exact main.2 r hr s hs apart
    · exact across hr hs
    · rw [Finset.inter_comm]
      exact across hs hr
    · exact padding_linear.2 r hr s hs apart

def lift (a : Nat → Bool) (x : Nat) : Bool := if x % 16 = 0 then a (x / 16) else true

private theorem lifted_home (a : Nat → Bool) : lift a ∘ home = a := by
  funext v
  have tag : home v % 16 = 0 := by unfold home; omega
  have read : home v / 16 = v := by unfold home; omega
  simp [lift,tag,read]

theorem pad_extend_exact (f : CNF Nat) (a : Nat → Bool) :
    (∃ b : Nat → Bool,b ∘ home = a ∧ (pad f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,eq,yes⟩
    have main : (f.relabel home).eval b = true :=
      (Bool.and_eq_true_iff.mp (CNF.eval_append .. ▸ yes)).1
    rwa [CNF.eval_relabel,eq] at main
  · intro yes
    refine ⟨lift a,lifted_home a,?_⟩
    have side : padding.eval (lift a) = true := by
      have sat : padding.eval (fun _ => true) = true := by decide +kernel
      rw [CNF.eval_congr (τ := fun _ => true) ?_,sat]
      intro v used
      obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp used
      have interval := padding_names hr (support_mem.mpr ⟨(v,b),hl,rfl⟩)
      have other : v % 16 ≠ 0 := by omega
      simp [lift,other]
    simpa only [pad,CNF.eval_append,CNF.eval_relabel,lifted_home a,side,Bool.and_true] using yes

theorem pad_sat (f : CNF Nat) : (pad f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨b,yes⟩
    exact ⟨b ∘ home,(pad_extend_exact f _).mp ⟨b,rfl,yes⟩⟩
  · rintro ⟨a,yes⟩
    obtain ⟨b,_,model⟩ := (pad_extend_exact f a).mpr yes
    exact ⟨b,model⟩

private theorem options_of_row {g : CNF Nat} {r : Clause Nat} {l : Lit}
    (hr : r ∈ g) (used : l ∈ r) :
    ∃ i : Fin g.length,g[i.val] = r ∧ (i.val,l) ∈ ChoicePair.options g.zipIdx := by
  obtain ⟨i,hi,read⟩ := List.mem_iff_getElem.mp hr
  let idx : Fin g.length := ⟨i,hi⟩
  exact ⟨idx,read,ChoicePair.offer_mem (ChoiceMatching.at_zip g idx) (read.symm ▸ used)⟩

theorem wedge_of_rows {g : CNF Nat} {x : Nat} (inside : rows x ⊆ g) : Bare.OppositeWedge g := by
  let p : Clause Nat := [(x,true),(x+1,true),(x+2,true)]
  let q : Clause Nat := [(x,false),(x+3,true),(x+4,true)]
  let r : Clause Nat := [(x,true),(x+5,true),(x+6,true)]
  have hp : p ∈ g := inside (by simp [rows,p])
  have hq : q ∈ g := inside (by simp [rows,q])
  have hr : r ∈ g := inside (by simp [rows,r])
  obtain ⟨i,ip,po⟩ := options_of_row hp (show (x,true) ∈ p by simp [p])
  obtain ⟨j,jq,qo⟩ := options_of_row hq (show (x,false) ∈ q by simp [q])
  obtain ⟨k,kr,ro⟩ := options_of_row hr (show (x,true) ∈ r by simp [r])
  have diff {m n : Fin g.length} {left right : Clause Nat} (hm : g[m.val] = left)
      (hn : g[n.val] = right) (different : left ≠ right) : m.val ≠ n.val := by
    intro same
    obtain rfl : m = n := Fin.ext same
    exact different (hm.symm.trans hn)
  exact ⟨(i.val,(x,true)),po,(j.val,(x,false)),qo,(k.val,(x,true)),ro,
    diff ip jq (by simp [p,q]),diff jq kr (by simp [q,r]),diff ip kr (by simp [p,r]),
    by simp [Std.Sat.Literal.negate],rfl⟩

theorem obstruction_of_wedge {t g : CNF Nat} (wedge : Bare.OppositeWedge g) : Obstruction t g := by
  obtain ⟨a,ha,b,hb,c,hc,ab,bc,ac,opp,same⟩ := wedge
  have first : Conflict t a.2 b.2 := .inl opp
  have second := conflict_symm (show Conflict t c.2 b.2 from .inl (same.symm.trans opp))
  exact ⟨a,ha,b,hb,c,hc,ab,bc,ac,first,second⟩

private theorem retained_wide {g : CNF Nat} {r : Clause Nat} {v : Nat} {b : Bool}
    (seen : r ∈ g) (width : r.length = 3) (apart : v ∉ support r) :
    r ∈ wideRows (g.restrict v b) := by
  have none (sign : Bool) : (v,sign) ∉ r :=
    fun used => apart (support_mem.mpr ⟨(v,sign),used,rfl⟩)
  have keep : r.filter (fun x => decide (x ≠ (v,!b))) = r := List.filter_eq_self.mpr
    (fun l used => decide_eq_true (fun eq => none (!b) (eq ▸ used)))
  refine List.mem_filter.mpr ⟨CNF.mem_restrict.mpr ⟨r,seen,none b,keep⟩,?_⟩
  exact decide_eq_true (by rw [width]; decide)

private theorem row_bounds {x v : Nat} {r : Clause Nat} (hr : r ∈ rows x) (used : v ∈ support r) :
    x ≤ v ∧ v ≤ x+6 := by
  obtain ⟨⟨w,b⟩,slot,rfl⟩ := support_mem.mp used
  simp [rows] at hr
  rcases hr with rfl | rfl | rfl <;> simp at slot <;> omega

theorem survives_one_pin (f : CNF Nat) (v : Nat) (b : Bool) :
    Obstruction (base ((pad f).restrict v b)) (wideRows ((pad f).restrict v b)) := by
  let x := if v < 8 then 8 else 1
  have placed : rows x ⊆ padding := by
    intro r used
    by_cases early : v < 8
    · exact List.mem_append_right _ (by simpa only [x,ite_eq_left early] using used)
    · exact List.mem_append_left _ (by simpa only [x,ite_eq_right early] using used)
  have retained : rows x ⊆ wideRows ((pad f).restrict v b) := by
    intro r used
    have apart : v ∉ support r := by
      intro key
      have ⟨lower,upper⟩ := row_bounds used key
      by_cases early : v < 8
      · simp only [x,ite_eq_left early] at lower
        omega
      · simp only [x,ite_eq_right early] at upper
        omega
    exact retained_wide (List.mem_append_right _ (placed used)) ((padding_linear.1 r (placed used)).1) apart
  exact obstruction_of_wedge (wedge_of_rows retained)

theorem pad_stalls {f : CNF Nat} (linear : HornPair.LinearThree f) :
    IndexedProbing.Closure.finish (pad f) = (true,none,pad f) := by
  apply (finish_unchanged_iff_obstructions (linearlyPlaced_of_linear (pad_linear linear))).mpr
  refine ⟨wedge_of_rows (fun r used => List.mem_append_right _ (List.mem_append_left _ used)),?_⟩
  exact fun l _ => survives_one_pin f l.1 (!l.2)

theorem pad_routes_directly {f : CNF Nat} (linear : HornPair.LinearThree f) :
    (geometryCheck (pad f) && stallsAtInput (pad f)) = true := by
  have geometry := linearlyPlaced_of_linear (pad_linear linear)
  exact Bool.and_eq_true_iff.mpr
    ⟨(geometryCheck_exact _).mpr geometry,(stallsAtInput_exact geometry).mpr (pad_stalls linear)⟩

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.MatchingFrame.StallPadding

