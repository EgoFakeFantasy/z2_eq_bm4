import Z2BM4.Converse.StandardCertificateTrace
import Z2BM4.Converse.DiagramPairing

/-! Arithmetic masks for the ancestry of a standard finite matrix. -/
namespace Z2BM4.StandardCertificateTrace
open Item1SchemaChallenge YesMetaZFC.BMS

abbrev pair (x y : Nat) := DiagramColumns.pair (M := fullModel) x y

theorem beta_le {w i x : Nat} (e : DiagramFormula.EntryValue (M := fullModel) w i x) : x ≤ w := by
  rw [← (betaEntry w i x).mp e]
  exact Nat.le_trans (Nat.mod_le ..) (Nat.unpair_left_le w)

theorem left_le_pair (i j : Nat) : i ≤ pair i j := Nat.le_add_left i _

theorem right_le_pair (i j : Nat) : j ≤ pair i j := by
  change j ≤ (i+j)*(i+j)+i
  obtain hz|hp := Nat.eq_zero_or_pos (i+j)
  · omega
  · have hs := Nat.mul_le_mul_left (i+j) hp
    rw [Nat.mul_one] at hs
    omega

def key (k i j : Nat) := pair k (pair i j)

def ancestryMask (H : Nat) (a : ValidArray) : Nat :=
  let ks := (List.range H).flatMap fun k =>
    (List.range a.raw.length).flatMap fun i =>
      (List.range a.raw.length).filterMap fun j =>
        if isAncestor a.raw k i j then some (key k i j) else none
  let n := key H a.raw.length a.raw.length + 1
  vector (n := n) fun i => if i.val ∈ ks then 1 else 0

private theorem pair_mono {a b c d : Nat} (ac : a≤c) (bd : b≤d) : pair a b ≤ pair c d := by
  change (a+b)*(a+b)+a ≤ (c+d)*(c+d)+c
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add ac bd) (Nat.add_le_add ac bd)) ac

theorem ancestryMask_at (H : Nat) (a : ValidArray) {k i j : Nat} (kh : k<H) (iw : i<a.raw.length) (jw : j<a.raw.length) :
    DiagramFormula.EntryValue (M := fullModel) (ancestryMask H a) (key k i j) 1 ↔ isAncestor a.raw k i j = true := by
  let n := key H a.raw.length a.raw.length+1
  have h : key k i j < n := Nat.lt_succ_of_le (pair_mono kh.le (pair_mono iw.le jw.le))
  unfold ancestryMask
  rw [show key k i j = ((⟨key k i j,h⟩ : Fin n) : Nat) from rfl,vectorEntry]
  simp only [List.mem_flatMap,List.mem_range,List.mem_filterMap]
  split
  next hit =>
    simp only [true_iff]
    obtain ⟨k',_,i',_,j',_,test⟩ := hit
    split at test
    next yes =>
      have e : key k' i' j' = key k i j := Option.some.inj test
      obtain ⟨rfl,s⟩ := DiagramPairing.injective fullModel_models e
      obtain ⟨rfl,rfl⟩ := DiagramPairing.injective fullModel_models s
      exact yes
    next => contradiction
  next miss =>
    simp only [Nat.zero_ne_one,false_iff]
    intro edge
    apply miss
    exact ⟨k,kh,i,iw,j,jw,by simp [edge]⟩

end Z2BM4.StandardCertificateTrace
