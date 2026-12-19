import ResidualChainResourceTicketQuotientNative
import ResidualChainResourceLiveDemandSplitNative

/-! A satisfiable complementary triple pair rules out Horn orientation after the quotient. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Barrier

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock
open SignedPropagationSubstitution (signedValue)
open LiveDemand

set_option maxHeartbeats 730000

def flip (l : Literal Nat) : Literal Nat := (l.1,!l.2)

def positive : Clause Nat := [(0,true),(1,true),(2,true)]

def negative : Clause Nat := positive.map flip

def padding (cap : Nat) : CNF Nat := (List.range cap).map fun i => [(0,true),(1,true),(i+3,true)]

def bridges (cap : Nat) (f : CNF Nat) : CNF Nat :=
  f.distinctVars.map fun v => [(0,true),(1,true),(v+(cap+3),true)]

def pad (cap : Nat) (f : CNF Nat) : CNF Nat :=
  [positive,negative] ++ padding cap ++ bridges cap f ++ f.relabel (fun v => v+(cap+3))

theorem head_positive (cap : Nat) (f : CNF Nat) : positive ∈ pad cap f := by simp [pad]

theorem head_negative (cap : Nat) (f : CNF Nat) : negative ∈ pad cap f := by simp [pad]

theorem pad_width (cap : Nat) {f : CNF Nat} (well : f.IsExactThreeDistinct) : (pad cap f).IsExactThreeDistinct := by
  intro r used
  rcases List.mem_append.mp used with extra | source
  · rcases List.mem_append.mp extra with prior | link
    · rcases List.mem_append.mp prior with marker | filler
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at marker
        rcases marker with rfl | rfl <;> decide
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp filler
        exact Clause.isExactThreeDistinct_iff.mpr ⟨_,_,_,rfl,by omega,by omega,by omega⟩
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp link
      exact Clause.isExactThreeDistinct_iff.mpr ⟨_,_,_,rfl,by omega,by omega,by omega⟩
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp source
    obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp (well c hc)
    apply Clause.isExactThreeDistinct_iff.mpr
    refine ⟨_,_,_,rfl,?_,?_,?_⟩
    all_goals
      dsimp
      omega

theorem pad_sat (cap : Nat) (f : CNF Nat) : (pad cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    rw [pad,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel] at yes
    exact ⟨_,yes.2⟩
  · rintro ⟨a,yes⟩
    let extend (v : Nat) := if v < cap+3 then v == 0 else a (v-(cap+3))
    refine ⟨extend,?_⟩
    rw [pad,CNF.eval_append,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,CNF.eval_relabel]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · have lo0 : 0 < cap+3 := by omega
      have lo1 : 1 < cap+3 := by omega
      have lo2 : 2 < cap+3 := by omega
      simp [positive,negative,flip,extend,lo0,lo1,lo2,CNF.eval_cons,Clause.eval_cons,Literal.eval]
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
      have lo0 : 0 < cap+3 := by omega
      simp [Clause.eval_cons,Literal.eval,extend,lo0]
    · apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
      have lo0 : 0 < cap+3 := by omega
      simp [Clause.eval_cons,Literal.eval,extend,lo0]
    · have same : extend ∘ (fun v => v+(cap+3)) = a := by
        funext v
        simp [Function.comp_apply,extend]
      rw [same]
      exact yes

theorem pad_name_count (cap : Nat) (f : CNF Nat) : cap < (pad cap f).distinctVars.length := by
  have included : (List.range (cap+3)) ⊆ (pad cap f).distinctVars := by
    intro v seen
    apply CNF.mem_distinctVars.mpr
    have small := List.mem_range.mp seen
    by_cases below : v < 3
    · refine CNF.mem_vars.mpr ⟨positive,head_positive cap f,true,?_⟩
      have opts : v = 0 ∨ v = 1 ∨ v = 2 := by omega
      rcases opts with rfl | rfl | rfl <;> simp [positive]
    · let i := v-3
      have range : i < cap := by dsimp [i]; omega
      have name : i+3 = v := by dsimp [i]; omega
      refine CNF.mem_vars.mpr ⟨[(0,true),(1,true),(i+3,true)],?_,true,?_⟩
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr range))))
      · simp [name]
  have bound : (List.range (cap+3)).toFinset ⊆ (pad cap f).distinctVars.toFinset :=
    fun v hv => List.mem_toFinset.mpr (included (List.mem_toFinset.mp hv))
  have count := Finset.card_le_card bound
  rw [List.toFinset_card_of_nodup List.nodup_range,List.length_range,
    List.toFinset_card_of_nodup (CNF.nodup_distinctVars _)] at count
  omega

theorem pad_primal_star (cap : Nat) (f : CNF Nat) {v : Nat} (live : v ∈ (pad cap f).vars) :
    ∃ r ∈ pad cap f, 0 ∈ r.map Prod.fst ∧ v ∈ r.map Prod.fst := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp hr with extra | source
  · have root : 0 ∈ r.map Prod.fst := by
      rcases List.mem_append.mp extra with early | joins
      · rcases List.mem_append.mp early with marker | fresh
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at marker
          rcases marker with rfl | rfl <;> simp [positive,negative,flip]
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp fresh
          simp
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp joins
        simp
    exact ⟨r,List.mem_append_left _ extra,root,List.mem_map_of_mem (f := Prod.fst) hl⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp source
    obtain ⟨l,hu,same⟩ := List.mem_map.mp hl
    have original : l.1 ∈ f.distinctVars := CNF.mem_distinctVars.mpr
      (CNF.mem_vars.mpr ⟨q,hq,l.2,by simpa only [Prod.eta] using hu⟩)
    have name : l.1+(cap+3) = v := congrArg Prod.fst same
    refine ⟨[(0,true),(1,true),(l.1+(cap+3),true)],?_,by simp,by simp [name]⟩
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem original))

private theorem flip_count (r : Clause Nat) :
    (r.filter Prod.snd).length + ((r.map flip).filter Prod.snd).length = r.length := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    rcases l with ⟨v,b⟩
    cases b <;> simp [flip] <;> omega

private theorem orientation_flip (mask : Nat → Bool) (r : Clause Nat) :
    PolarityChange.row mask (r.map flip) = (PolarityChange.row mask r).map flip := by
  simp only [PolarityChange.row,List.map_map,Function.comp_def]
  apply List.map_congr_left
  rintro ⟨v,b⟩ _
  cases b <;> cases h : mask v <;> simp [flip,PolarityChange.lit,signedValue,h]

theorem opposite_triples_block_horn {f : CNF Nat} {r : Clause Nat} (width : r.length = 3)
    (forward : r ∈ f) (reverse : r.map flip ∈ f) : ¬ Orientation.Renamable f := by
  rintro ⟨m,oriented⟩
  have a : (PolarityChange.row m r).IsHorn := oriented _ (List.mem_map_of_mem forward)
  have b : (PolarityChange.row m (r.map flip)).IsHorn := oriented _ (List.mem_map_of_mem reverse)
  rw [orientation_flip] at b
  have length : (PolarityChange.row m r).length = 3 := by simp [PolarityChange.row,width]
  change ((PolarityChange.row m r).filter Prod.snd).length ≤ 1 at a
  change (((PolarityChange.row m r).map flip).filter Prod.snd).length ≤ 1 at b
  have sum := flip_count (PolarityChange.row m r)
  omega

private theorem rename_flip (s : SignedPropagationSubstitution.Substitution Nat) (r : Clause Nat) :
    (r.map flip).map (SignedPropagationSubstitution.rename s) = (r.map (SignedPropagationSubstitution.rename s)).map flip := by
  simp only [List.map_map,Function.comp_def]
  apply List.map_congr_left
  rintro ⟨v,b⟩ _
  cases b <;> cases h : (s v).2 <;> simp [flip,SignedPropagationSubstitution.rename,signedValue,h]

theorem residual_not_horn {cap : Nat} {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    ¬ Orientation.Renamable (prepare (Split.encode (pad cap f))) := by
  let g := pad cap f
  let row := residualRow g positive
  have first : row ∈ prepare (Split.encode g) := by
    rw [image_residual (pad_width cap well)]
    exact List.mem_dedup.mpr (List.mem_map_of_mem (head_positive cap f))
  have same : residualRow g negative = row.map flip := by
    simp only [negative,residualRow,List.map_reverse,rename_flip,row]
  have second : row.map flip ∈ prepare (Split.encode g) := by
    rw [← same,image_residual (pad_width cap well)]
    exact List.mem_dedup.mpr (List.mem_map_of_mem (head_negative cap f))
  exact opposite_triples_block_horn (by simp [row,residualRow,positive]) first second

theorem quotient_declines {cap : Nat} {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    inspect cap (Split.encode (pad cap f)) = none := by
  have large : cap < (prepare (Split.encode (pad cap f))).distinctVars.length := by
    rw [residual_name_count (pad_width cap well)]
    exact pad_name_count cap f
  have no : Orientation.decideHorn (prepare (Split.encode (pad cap f))) = none := by
    cases ans : Orientation.decideHorn (prepare (Split.encode (pad cap f))) with
    | none => rfl
    | some b => exact (residual_not_horn well ((Orientation.decideHorn_spec _ _).mp ans).1).elim
  simp [inspect,terminal,Nat.not_le_of_lt large,no]

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.Barrier
