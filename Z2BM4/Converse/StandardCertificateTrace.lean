import Z2BM4.Converse.ExpansionCertificate
import Z2BM4.Converse.DiagramColumns
import Mathlib.Logic.Godel.GodelBetaFunction

/-! Reading finite certificate tables in the standard number model. The same
Gödel beta formula is available in the arithmetic language of a presentation. -/
namespace Z2BM4.StandardCertificateTrace
open Item1SchemaChallenge

theorem below_iff (x y : Nat) : DiagramColumns.below (M := fullModel) x y ↔ x < y := by
  change (∃ d, x+(d+1)=y) ↔ x<y
  exact ⟨fun ⟨d,hd⟩ => by omega,fun h => ⟨y-x-1,by omega⟩⟩

theorem betaEntry (code i v : Nat) :
    DiagramFormula.EntryValue (M := fullModel) code i v ↔ Nat.beta code i = v := by
  change (∃ b c : Nat,
    (( (∃ d : Nat, b+(d+1)=c) ∧ c*c+b=code) ∨ (¬(∃ d : Nat, b+(d+1)=c) ∧ b*b+b+c=code)) ∧
    ∃ q d : Nat, b=q*((i+1)*c+1)+v ∧ v+(d+1)=(i+1)*c+1) ↔ _
  have less (b c : Nat) : (∃ d : Nat, b+(d+1)=c) ↔ b<c := by
    constructor
    · rintro ⟨d,h⟩; omega
    · exact fun h => ⟨c-b-1,by omega⟩
  have pair (b c : Nat) : ((b<c ∧ c*c+b=code) ∨ (¬b<c ∧ b*b+b+c=code)) ↔ Nat.pair b c=code := by
    by_cases h : b<c <;> simp [Nat.pair,h,Nat.add_assoc]
  simp only [less,pair]
  have remainder (b c : Nat) : (∃ q d : Nat, b=q*((i+1)*c+1)+v ∧ v+(d+1)=(i+1)*c+1) ↔
      b % ((i+1)*c+1) = v := by
    let s := (i+1)*c+1
    have pos : 0 < s := Nat.succ_pos _
    change (∃ q d : Nat, b=q*s+v ∧ v+(d+1)=s) ↔ b%s=v
    constructor
    · rintro ⟨q,d,rfl,hd⟩
      rw [Nat.mul_comm q s,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    · rintro rfl
      have r := Nat.mod_lt b pos
      exact ⟨b/s,s-b%s-1,by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div],by omega⟩
  simp only [remainder]
  constructor
  · rintro ⟨b,c,rfl,h⟩
    simpa only [Nat.beta,Nat.unpair_pair] using h
  · exact fun h => ⟨_,_,Nat.pair_unpair code,h⟩

def vector {n : Nat} (f : Fin n → Nat) : Nat := Nat.unbeta (List.ofFn f)

theorem vectorEntry {n : Nat} (f : Fin n → Nat) (i : Fin n) (v : Nat) :
    DiagramFormula.EntryValue (M := fullModel) (vector f) i v ↔ f i = v := by
  rw [betaEntry,vector]
  have h := Nat.beta_unbeta_coe (List.ofFn f) (⟨i.val,by simp⟩ : Fin (List.ofFn f).length)
  change (Nat.unbeta (List.ofFn f)).beta i = (List.ofFn f)[i.val] at h
  rw [h,List.getElem_ofFn]

end Z2BM4.StandardCertificateTrace
