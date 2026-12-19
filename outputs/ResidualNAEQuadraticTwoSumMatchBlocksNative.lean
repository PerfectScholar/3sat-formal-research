import ResidualNAEQuadraticTwoSumMatchBlocks
import ResidualNAEQuadraticTwoSumCheckedNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match

open Cslib Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 550000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

abbrev keyCode := encKey
abbrev rosterCode := encList keyCode
abbrev rowsCode := encList encCoupling
abbrev rateCode := encPair encIntBin (encPair encIntBin encIntBin)
abbrev layoutCode := encPair rosterCode rateCode
abbrev blockCode := encPair keyCode (encOption keyCode)
abbrev blockListCode := encList blockCode
abbrev sourceCode := encPair rowsCode rosterCode
abbrev Candidate := (List Coupling × List Key) × Layout
abbrev candidateCode := encPair sourceCode layoutCode

private abbrev K := keyCode
private abbrev Ks := rosterCode
private abbrev W := rowsCode
private abbrev L := layoutCode
private abbrev C := candidateCode
private abbrev E := encPair K K
private abbrev B := blockCode
private abbrev Bs := blockListCode
private abbrev I := encIntBin

theorem bias_read_poly : ComputableInPolyTime (fun p : List Coupling × (Key × Key) =>
    bias p.1 p.2.1 p.2.2) (encPair W E) I := intBin_sub' parallel_poly crossed_poly

private theorem rate_read_poly : ComputableInPolyTime (fun p : Layout × (Key × Key) =>
    rate p.1 p.2.1 p.2.2) (encPair L E) I := by
  let d := fst L E
  let q := snd L E
  let hitP := contains d.fst' q.fst'
  let hitQ := contains d.fst' q.snd'
  let cs := d.snd'
  exact hitP.ite (hitQ.ite cs.fst' cs.snd'.snd') (hitQ.ite cs.snd'.snd' cs.snd'.fst')

private theorem differs_poly : ComputableInPolyTime (fun p : Candidate × (Key × Key) =>
    bias p.1.1.1 p.2.1 p.2.2 != rate p.1.2 p.2.1 p.2.2) (encPair C E) encBool := by
  let cfg := fst C E
  let pq := snd C E
  let actual := bias_read_poly.comp (cfg.fst'.fst'.prod pq)
  let expected := rate_read_poly.comp (cfg.snd'.prod pq)
  exact bool_not.comp (beq actual expected)

private theorem neighbours_poly : ComputableInPolyTime (fun p : Candidate × Key =>
    neighbours p.1.1.1 p.1.2 p.1.1.2 p.2) (encPair C K) Ks := by
  let V := encPair C K
  let core := fst V K
  let q := snd V K
  let p := core.snd'
  let notSelf := bool_not.comp (beq q p)
  let different := differs_poly.comp (core.fst'.prod (p.prod q))
  exact filterWithInput (test := fun (d : Candidate × Key) (q : Key) =>
    (q != d.2) && (bias d.1.1.1 d.2 q != rate d.1.2 d.2 q))
    (fst C K).fst'.snd' (bool_and' notSelf different)

theorem matching_poly : ComputableInPolyTime (fun p : Candidate => matching p.1.1 p.1.2 p.2) C encBool := by
  let size := (length_list K).comp neighbours_poly
  exact allWithInput (test := fun (p : Candidate) (k : Key) =>
    decide ((neighbours p.1.1 p.2 p.1.2 k).length ≤ 1)) (fst sourceCode L).snd'
    (unary_le' size (const 1))

private theorem keys_poly : ComputableInPolyTime keys B Ks := by
  let q := optionElimWithInput (body := fun (_ : Block) (v : Key) => [v])
    (snd K (encOption K)) (const []) (cons' (snd B K) (const []))
  exact (cons' (fst K (encOption K)) q).of_enc_eq (fun ⟨_,x⟩ => by cases x <;> rfl)

private theorem vertices_poly : ComputableInPolyTime vertices Bs Ks := by
  exact flatMapWithInput (f := fun (_ : List Block) (b : Block) => keys b) id'
    (keys_poly.comp (snd Bs B))

private theorem changed_poly : ComputableInPolyTime (fun p : Candidate =>
    changed p.1.1 p.1.2 p.2) C Bs := by
  let ps := (fst sourceCode L).snd'
  let broken := filterWithInput (test := fun (d : Candidate) (e : Key × Key) =>
    bias d.1.1 e.1 e.2 != rate d.2 e.1 e.2) ((pairs_poly K).comp ps) differs_poly
  let p := fst K K
  let q := snd K K
  exact (map (p.prod ((optionSome K).comp q))).comp broken

theorem blocks_poly : ComputableInPolyTime (fun p : Candidate => blocks p.1.1 p.1.2 p.2) C Bs := by
  let ps := (fst sourceCode L).snd'
  let used := vertices_poly.comp changed_poly
  let member := contains (used.comp (fst C K)) (snd C K)
  have singles := filterWithInput (test := fun (p : Candidate) (k : Key) =>
    !(vertices (changed p.1.1 p.1.2 p.2)).contains k) ps (bool_not.comp member)
  let single := (id' (encIn := K)).prod (const (encOut := encOption K) none)
  exact listAppend' changed_poly ((map single).comp singles)

#print axioms bias_read_poly
#print axioms matching_poly
#print axioms blocks_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Match
