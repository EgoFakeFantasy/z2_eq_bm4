import Z2BM4.Source.SchemaChallenge

namespace Item1PeirceQuantifiedInduction

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1TokenSource Item1TokenSource.Source

open Item1SchemaChallenge

local macro "headSteps" : tactic => `(tactic|
  repeat first
  | apply Pole.silent Silent.app
  | apply Pole.silent Silent.distribute
  | apply Pole.silent Silent.keep
  | apply Pole.silent Silent.identity)

private abbrev N := Item1StructuralExample.SortName.num

private abbrev S := Item1StructuralExample.SortName.set

private abbrev zero := FirstOrder.Term.app (σ := sig) (bound := [S]) (free := []) Func.zero .nil

private abbrev next := FirstOrder.Term.app (σ := sig) (bound := [N,S]) (free := []) Func.succ (.cons (.bvar .here) .nil)

abbrev sentence := inductionSentence language.toMembership zero next

end Item1PeirceQuantifiedInduction
