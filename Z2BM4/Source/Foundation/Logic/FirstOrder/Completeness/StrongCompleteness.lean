import Z2BM4.Source.Foundation.Logic.FirstOrder.Completeness.TruthLemma
import Z2BM4.Source.Foundation.Logic.FirstOrder.Completeness.Schedule
import Z2BM4.Source.Foundation.Logic.FirstOrder.HenkinConservativity

/-!
# 内在 Henkin 签名上的强完备性

本模块先收束已经处于 `HSignature σ` 中、且背景公理不含见证常量的理论。典范模型
直接解释该内在签名，不再携带 admissibility、句子闭合证书或任意变量环境。

任意原签名理论到本终点的保守提升属于独立的签名迁移层，不在这里恢复旧兼容接口。
-/

namespace YesMetaZFC
namespace Logic
namespace FirstOrder
namespace Completeness
namespace Henkin

open HenkinSignature

universe u v w x

namespace CanonicalModel

/-- 任意 Henkin 完成结果的典范模型都满足背景理论。 -/
theorem models_background {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)} {background : Background T}
    (result : Result background) :
    Theory.Models (model result) T := by
  intro sentence hSentence
  have hCandidate := result.contains_background hSentence
  simpa [Formula.TrueIn, canonical_env] using
    (truth_lemma result sentence).mpr hCandidate

end CanonicalModel

namespace Construction

noncomputable section

/-- 从目标否定开始完成背景理论。 -/
def refutation_result {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ)
    (sentence : Sentence (HSignature σ))
    (hNotDerives : ¬ Derives T [] sentence) :
    Result background :=
  result (Stage.refutation_seed background sentence hNotDerives) schedule

/-- 反例完成结果保留种子中的目标否定。 -/
theorem refutation_result_contains_neg {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ)
    (sentence : Sentence (HSignature σ))
    (hNotDerives : ¬ Derives T [] sentence) :
    (refutation_result background schedule sentence hNotDerives).candidate
      (.neg sentence) := by
  change
    candidate (Stage.refutation_seed background sentence hNotDerives)
      schedule (.neg sentence)
  exact candidate_of_initial (by
    simp [Stage.refutation_seed, Stage.seed])

end

end Construction

/-- 不可推导闭句由 seeded 典范模型给出真实反模型。 -/
theorem exists_countermodel_of_not_derives
    {σ : Signature.{u, v, w}} [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)}
    (background : Background T) (schedule : Schedule σ)
    (sentence : Sentence (HSignature σ))
    (hNotDerives : ¬ Derives T [] sentence) :
    ∃ M : Structure.{u, max u v, w, max v w} (HSignature σ),
      Theory.Models M T ∧ ¬ sentence.TrueIn M := by
  let result :=
    Construction.refutation_result
      background schedule sentence hNotDerives
  have hModels :
      Theory.Models (CanonicalModel.model result) T :=
    CanonicalModel.models_background result
  have hNegCandidate : result.candidate (.neg sentence) :=
    Construction.refutation_result_contains_neg
      background schedule sentence hNotDerives
  have hNegSatisfies :
      Formula.satisfies (CanonicalModel.canonical_env result)
        (.neg sentence) :=
    (CanonicalModel.truth_lemma result (.neg sentence)).mpr hNegCandidate
  exact
    ⟨CanonicalModel.model result, hModels, by
      simpa [Formula.TrueIn, CanonicalModel.canonical_env,
        Formula.satisfies] using hNegSatisfies⟩

/-- 无见证背景理论的强完备性。 -/
theorem strong_completeness {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory (HSignature σ)} (schedule : Schedule σ)
    (hAvoids :
      ∀ {sentence : Sentence (HSignature σ)}, T sentence →
        ∀ sort index, ¬ Formula.usesWitness sort index sentence)
    {sentence : Sentence (HSignature σ)}
    (hEntails :
      Theory.SemanticallyEntails.{u, max u v, w, max v w}
        T sentence) :
    Derives T [] sentence := by
  apply Classical.byContradiction
  intro hNotDerives
  have hConsistent : Derives.Consistent T (free := []) [] := by
    intro hFalse
    exact hNotDerives (Derives.falsum_elim hFalse)
  let background : Background T :=
    ⟨hConsistent, hAvoids⟩
  rcases exists_countermodel_of_not_derives
      background schedule sentence hNotDerives with
    ⟨M, hModels, hRefutes⟩
  exact hRefutes (hEntails M hModels)

end Henkin

/-! ## 原签名上的强完备性终点 -/

open HenkinSignature

/-- 任意原签名理论在公平 Henkin 调度下满足强完备性。 -/
theorem strong_completeness {σ : Signature.{u, v, w}}
    [DecidableEq σ.SortSymbol]
    {T : Theory σ} (schedule : Henkin.Schedule σ)
    {sentence : Sentence σ}
    (hEntails :
      Theory.SemanticallyEntails.{u, v, w, max v w} T sentence) :
    Derives T [] sentence := by
  apply Derives.lowerHenkin
  exact Henkin.strong_completeness schedule
    (fun hSentence => liftTheory_avoids hSentence)
    (semanticallyEntails_lift hEntails)

end Completeness
end FirstOrder
end Logic
end YesMetaZFC
