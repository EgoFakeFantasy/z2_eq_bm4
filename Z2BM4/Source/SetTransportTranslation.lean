import Z2BM4.Source.ChallengeCompiler
import Z2BM4.Source.NameAssignmentLogic
import Z2BM4.Source.SetTransport
import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Structural

namespace Item1SetTransportTranslation

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1GradedEquality

private abbrev N := Item1StructuralExample.SortName.num

private abbrev S := Item1StructuralExample.SortName.set

private abbrev Form := OpenFormula sig

private abbrev tr {B F} (a : Formula sig B F) := translate language a

private abbrev pt {B F} (x y : Term sig B F S) := pointEq language x y

/-- A syntactic property of genuine Z₂ trees. The parameter lists the
permitted theory sentences. -/
def Safe (allow : Theory sig) : {F : SortContext sig} → {a : Form F} → HilbertDerivation Z2 F a → Prop
  | _,_,.logical_axiom ax => ¬ Item1NameAssignmentLogic.requiresSetTransport ax
  | _,_,.theory_axiom (sentence := a) _ => allow a
  | _,_,.modus_ponens x f => Safe allow x ∧ Safe allow f
  | _,_,.forall_generalization x | _,_,.free_substitution _ x | _,_,.free_strengthening x => Safe allow x

def Proven (allow : Theory sig) {F} (a : Form F) := ∃ D : HilbertDerivation Z2 F a, Safe allow D

variable {allow : Theory sig} {F : SortContext sig} {a b c : Form F}

private theorem ax (rule : HilbertBaseAxiom sig a) (ok : ¬ Item1NameAssignmentLogic.requiresSetTransport rule := by first | exact id | intro h; cases h) :
    Proven allow a := ⟨_,show Safe allow (.logical_axiom rule) from ok⟩

private theorem mp (f : Proven allow (.imp a b)) (x : Proven allow a) : Proven allow b := by
  obtain ⟨d,p⟩ := f
  obtain ⟨e,q⟩ := x
  exact ⟨.modus_ponens e d,q,p⟩

private theorem gen {i} {a : Form (i::F)} (p : Proven allow a) : Proven allow (a.forallFreeTop i) := by
  obtain ⟨d,ok⟩ := p
  exact ⟨.forall_generalization d,ok⟩

private theorem rename {G} (ρ : VariableRenaming F G) (p : Proven allow a) : Proven allow (a.renameFree ρ) := by
  obtain ⟨d,ok⟩ := p
  rw [← Formula.substituteFree_of_renaming]
  exact ⟨.free_substitution _ d,ok⟩

private abbrev J (allow : Theory sig) (Γ : Context sig F) (a : Form F) := Proven allow (Context.discharge Γ a)

private theorem pureId (a : Form F) : Proven allow (.imp a a) :=
  mp (mp (ax (.implication_distribution a (.imp a a) a)) (ax (.weakening a (.imp a a)))) (ax (.self_implication a))

private theorem liftP (Γ : Context sig F) (ha : Proven allow a) : J allow Γ a := by
  induction Γ generalizing a with
  | nil => exact ha
  | cons p Γ ih => exact ih (mp (ax (.weakening a p)) ha)

private theorem app {Γ : Context sig F} (f : J allow Γ (.imp a b)) (x : J allow Γ a) : J allow Γ b := by
  induction Γ generalizing a b with
  | nil => exact mp f x
  | cons h Γ ih => exact ih (ih (liftP Γ (ax (.implication_distribution h a b))) f) x

private theorem wk {Γ : Context sig F} (extra : Form F) (x : J allow Γ a) : J allow (extra::Γ) a :=
  app (Γ := Γ) (liftP Γ (ax (.weakening a extra))) x

private theorem var {Γ : Context sig F} (m : a ∈ Γ) : J allow Γ a := by
  induction Γ with
  | nil => cases m
  | cons h Γ ih =>
    rcases List.mem_cons.mp m with rfl | mem
    · exact liftP Γ (pureId a)
    · exact wk _ (ih mem)

private theorem introP {Γ : Context sig F} (x : J allow (a::Γ) b) : J allow Γ (.imp a b) := x

private abbrev Bi (allow : Theory sig) (guard a b : Form F) :=
  J allow [guard] (.imp a b) ∧ J allow [guard] (.imp b a)

private theorem reflB (guard a : Form F) : Bi allow guard a a :=
  ⟨liftP _ (pureId a),liftP _ (pureId a)⟩

private theorem fromIff {guard : Form F} (p : J allow [guard] (.iff a b)) : Bi allow guard a b :=
  ⟨app (liftP _ (ax (.biconditional_elim_left a b))) p, app (liftP _ (ax (.biconditional_elim_right a b))) p⟩

private theorem toIff {Γ : Context sig F} (h : J allow Γ (.imp a b)) (g : J allow Γ (.imp b a)) :
    J allow Γ (.iff a b) := app (app (liftP _ (ax (.biconditional_intro a b))) h) g

private theorem impMap {Γ : Context sig F} {a' b' : Form F} (d : J allow Γ (.imp a' a)) (e : J allow Γ (.imp b b')) :
    J allow Γ (.imp (.imp a b) (.imp a' b')) := by
  apply introP; apply introP
  exact app (wk _ (wk _ e)) (app (var (.tail _ List.mem_cons_self)) (app (wk _ (wk _ d)) (var List.mem_cons_self)))

private theorem conjMap {Γ : Context sig F} {a' b' : Form F} (d : J allow Γ (.imp a a')) (e : J allow Γ (.imp b b')) :
    J allow Γ (.imp (.conj a b) (.conj a' b')) := by
  apply introP
  have pair : J allow (.conj a b :: Γ) (.conj a b) := var List.mem_cons_self
  exact app (app (liftP _ (ax (.conjunction_intro a' b'))) (app (wk _ d)
    (app (liftP _ (ax (.conjunction_elim_left a b))) pair))) (app (wk _ e)
    (app (liftP _ (ax (.conjunction_elim_right a b))) pair))

private theorem disjMap {Γ : Context sig F} {a' b' : Form F} (d : J allow Γ (.imp a a')) (e : J allow Γ (.imp b b')) :
    J allow Γ (.imp (.disj a b) (.disj a' b')) := by
  apply app (app (liftP _ (ax (.disjunction_elimination a b (.disj a' b')))) _)
  · apply introP
    exact app (liftP _ (ax (.disjunction_intro_right a' b'))) (app (wk _ e) (var List.mem_cons_self))
  · apply introP
    exact app (liftP _ (ax (.disjunction_intro_left a' b'))) (app (wk _ d) (var List.mem_cons_self))

private theorem iffMap {Γ : Context sig F} {a' b' : Form F} (aForward : J allow Γ (.imp a a')) (aBack : J allow Γ (.imp a' a))
    (bForward : J allow Γ (.imp b b')) (bBack : J allow Γ (.imp b' b)) :
    J allow Γ (.imp (.iff a b) (.iff a' b')) := by
  apply introP
  have h : J allow (.iff a b :: Γ) (.iff a b) := var List.mem_cons_self
  exact toIff (app (wk _ (impMap aBack bForward)) (app (liftP _ (ax (.biconditional_elim_left a b))) h))
    (app (wk _ (impMap bBack aForward)) (app (liftP _ (ax (.biconditional_elim_right a b))) h))

private theorem negMap {Γ : Context sig F} (d : J allow Γ (.imp b a)) : J allow Γ (.imp (.neg a) (.neg b)) := by
  apply introP
  apply app (liftP _ (ax (.negation_intro b)))
  apply introP
  exact app (app (liftP _ (ax (.negation_elimination a))) (app (wk _ (wk _ d)) (var List.mem_cons_self))) (var (.tail _ List.mem_cons_self))

private theorem generalizeUnder {i : sig.SortSymbol} {guard : Form F} {a : Form (i::F)}
    (d : J allow [guard.weakenFree i] a) : J allow [guard] (a.forallFreeTop i) := by
  have lifted := mp (ax (.forall_distribution i (guard.weakenFree i) a)) (gen d)
  exact introP (app (liftP _ lifted) (app (liftP _ (ax (.vacuous_forall i guard))) (var List.mem_cons_self)))

private theorem quantMap {i : sig.SortSymbol} {guard : Form F} {a b : Form (i::F)}
    (d : J allow [guard.weakenFree i] (.imp a b)) :
    J allow [guard] (.imp (a.forallFreeTop i) (b.forallFreeTop i)) ∧
    J allow [guard] (.imp (a.existsFreeTop i) (b.existsFreeTop i)) := by
  constructor
  · exact app (liftP _ (ax (.forall_distribution i a b))) (generalizeUnder d)
  · let t : OpenTerm sig (i::F) i := .fvar .here
    have emit : Proven allow (.imp b ((b.existsFreeTop i).weakenFree i)) := by
      have p := ax (allow := allow) (.exists_introduction i (b.abstractFreeTop.weakenFree i) t)
      rw [show (b.abstractFreeTop.weakenFree i).instantiateTop t = b from
        Formula.instantiateTop_weakenFree_abstractFreeTop i b] at p
      simpa only [Formula.existsFreeTop,Formula.weakenFree_existsE] using p
    have link : J allow [guard.weakenFree i] (.imp a ((b.existsFreeTop i).weakenFree i)) :=
      introP (app (liftP _ emit) (app (wk _ d) (var List.mem_cons_self)))
    exact app (liftP _ (ax (.exists_elimination i a (b.existsFreeTop i)))) (generalizeUnder link)

open Item1SetTransport (Assignment)

variable {B G : SortContext sig}

private theorem pointRefl (x : OpenTerm sig F S) : Proven allow (pt x x) := by
  unfold pt pointEq
  rw [← Formula.forallFreeTop_openBoundTop]
  apply gen
  exact toIff (Γ := []) (pureId _) (pureId _)

private def Rel {i : sig.SortSymbol} (allow : Theory sig) (guard : Form G) (x y : OpenTerm sig G i) : Prop :=
  (i ≠ S → x = y) ∧ ∀ e : i = S, J allow [guard] (pt (e ▸ x) (e ▸ y))

private theorem fixed {i} (guard : Form G) (x : OpenTerm sig G i) : Rel allow guard x x :=
  ⟨fun _ => rfl, fun _ => liftP _ (pointRefl _)⟩

private theorem nextRel {i} {x y : OpenTerm sig G i} {g : Form G} (r : Rel allow g x y) (s : sig.SortSymbol) :
    Rel allow (g.weakenFree s) (x.weakenFree s) (y.weakenFree s) := by
  refine ⟨fun non => congrArg (Term.weakenFree s) (r.1 non),?_⟩
  rintro rfl
  change J allow [g.weakenFree s] (pointEq language (x.weakenFree s) (y.weakenFree s))
  rw [← Item1SetTransport.weakPoint]
  exact rename (VariableRenaming.weaken s) (r.2 rfl)

private structure Related (allow : Theory sig) (guard : Form G) (u v : Assignment sig B F G) : Prop where
  bound {s} (i : Variable B s) : Rel allow guard (u.bound i) (v.bound i)
  free {s} (i : Variable F s) : Rel allow guard (u.free i) (v.free i)

private theorem Related.push {g : Form G} {u v : Assignment sig B F G} (r : Related allow g u v) (s : sig.SortSymbol) :
    Related allow (g.weakenFree s) (u.lift s) (v.lift s) where
  bound i := by
    cases i with
    | here => exact fixed _ _
    | there i => simpa [Assignment.lift,VariableSubstitution.liftBound] using nextRel (r.bound i) s
  free i := by simpa [Assignment.lift] using nextRel (r.free i) s

section Terms

variable {g : Form G} {u v : Assignment sig B F G} (r : Related allow g u v)

include r

set_option linter.unusedSectionVars false in
mutual
  private theorem termRel : {s : sig.SortSymbol} → (t : Term sig B F s) →
      Rel allow g (t.substituteMapped u.bound u.free) (t.substituteMapped v.bound v.free)
    | _, .bvar x => r.bound x
    | _, .fvar x => r.free x
    | _, .app f xs => by
      change Rel allow g (.app f _) (.app f _)
      rw [argsEq xs (language.functions f)]
      exact fixed _ _
  private theorem argsEq : {ss : SortContext sig} → (xs : Arguments sig B F ss) → S ∉ ss →
      xs.substituteMapped u.bound u.free = xs.substituteMapped v.bound v.free
    | _, .nil, _ => rfl
    | i::ss, .cons t ts, ok => by
      have h : S ≠ i ∧ S ∉ ss := by simpa [List.mem_cons,not_or] using ok
      change Arguments.cons _ _ = Arguments.cons _ _
      exact congr (congrArg Arguments.cons ((termRel t).1 (Ne.symm h.1))) (argsEq ts h.2)
end

end Terms

private theorem pointAt {x y : OpenTerm sig G S} {g : Form G} (h : J allow [g] (pt x y)) (n : OpenTerm sig G N) :
    Bi allow g (language.atom n x) (language.atom n y) := by
  apply fromIff
  let body : Formula sig [N] G := .iff (language.atom (.bvar .here) (x.weakenBound N))
    (language.atom (.bvar .here) (y.weakenBound N))
  have hit := app (liftP [g] (ax (.forall_specialization N body n))) h
  have cancel (a : OpenTerm sig G S) : (a.weakenBound N).substituteMapped (VariableSubstitution.instantiateTop n)
    VariableSubstitution.freeId = a := Term.instantiateTop_weakenBound n a
  simpa [body,cancel,Formula.instantiateTop,Formula.substitute,Formula.substituteMapped,
    Item1Comprehension.Membership.atom,Arguments.substituteMapped,Term.substituteMapped,
    Substitution.instantiateTop,VariableSubstitution.instantiateTop] using hit

private theorem transport (p : Formula sig B F) (clean : Item1SetTransport.NoSetEquality (S := S) p)
    {g : Form G} {u v : Assignment sig B F G} (r : Related allow g u v) :
    Bi allow g (p.substituteMapped u.bound u.free) (p.substituteMapped v.bound v.free) := by
  induction p generalizing G with
  | truth | falsum => exact reflB _ _
  | @equal B F i t w =>
    simp only [Formula.substituteMapped,(termRel r t).1 clean,(termRel r w).1 clean]
    exact reflB _ _
  | @rel B F sym xs =>
    cases sym
    have pair {ds} (eq : ds = [N,S]) (args : Arguments sig B F ds) :
        ∃ n y, args = eq.symm ▸ Arguments.cons n (.cons y .nil) := by
      subst ds
      match args with | .cons n (.cons y .nil) => exact ⟨n,y,rfl⟩
    obtain ⟨n,y,rfl⟩ := pair (ds := sig.relDomain ()) rfl xs
    simp only [Formula.substituteMapped,Arguments.substituteMapped,(termRel r n).1 language.distinct]
    exact pointAt ((termRel r y).2 rfl) _
  | neg a ih =>
    have h := ih clean r
    exact ⟨negMap h.2,negMap h.1⟩
  | imp a b i j =>
    have h := i clean.1 r
    have k := j clean.2 r
    exact ⟨impMap h.2 k.1,impMap h.1 k.2⟩
  | conj a b i j =>
    have h := i clean.1 r
    have k := j clean.2 r
    exact ⟨conjMap h.1 k.1,conjMap h.2 k.2⟩
  | disj a b i j =>
    have h := i clean.1 r
    have k := j clean.2 r
    exact ⟨disjMap h.1 k.1,disjMap h.2 k.2⟩
  | iff a b i j =>
    have h := i clean.1 r
    have k := j clean.2 r
    exact ⟨iffMap h.1 h.2 k.1 k.2,iffMap h.2 h.1 k.2 k.1⟩
  | forallE s a ih | existsE s a ih =>
    have h := ih clean (r.push s)
    rw [← Item1SetTransport.opened,← Item1SetTransport.opened] at h
    first
    | simpa only [Formula.forallFreeTop_openBoundTop,Formula.substituteMapped] using
        And.intro (quantMap h.1).1 (quantMap h.2).1
    | simpa only [Formula.existsFreeTop_openBoundTop,Formula.substituteMapped] using
        And.intro (quantMap h.1).2 (quantMap h.2).2

/-- A proof with no theory leaves and no set-equality substitution, for the
pointwise translation of an arbitrary occurrence of set-equality substitution. -/
theorem substitution (l r : OpenTerm sig F S) (p : Formula sig [S] F) :
    Proven allow (tr (.imp (.equal l r) (.imp (p.instantiateTop l) (p.instantiateTop r)))) := by
  let u : Assignment sig [S] F F := ⟨VariableSubstitution.instantiateTop l,VariableSubstitution.freeId⟩
  let v : Assignment sig [S] F F := ⟨VariableSubstitution.instantiateTop r,VariableSubstitution.freeId⟩
  have rel : Related allow (pt l r) u v := by
    constructor
    · intro i x
      cases x with
      | here => exact ⟨fun no => (no rfl).elim,fun _ => var List.mem_cons_self⟩
      | there x => cases x
    · intro i x; exact fixed _ _
  have proof := (transport (tr p) (Item1SetTransport.cleared language p) rel).1
  change Proven allow (.imp (pt l r) (.imp (tr (p.instantiateTop l)) (tr (p.instantiateTop r))))
  simp only [tr,Formula.instantiateTop,translateSub]
  exact proof

private theorem trRename {H} (p : Formula sig B F) (ρ : VariableRenaming F H) :
    tr (p.renameFree ρ) = (tr p).renameFree ρ := by
  rw [← Formula.substituteFree_of_renaming,← Formula.substituteFree_of_renaming]
  exact translateSub language p _

private theorem trWeaken (p : Formula sig B F) (i : sig.SortSymbol) :
    tr (p.weakenFree i) = (tr p).weakenFree i := trRename p (VariableRenaming.weaken i)

private theorem trAll {i} (p : Form (i::F)) : tr (p.forallFreeTop i) = (tr p).forallFreeTop i :=
  congrArg (Formula.forallE i) (translateSub language p _)

private theorem trEx {i} (p : Form (i::F)) : tr (p.existsFreeTop i) = (tr p).existsFreeTop i :=
  congrArg (Formula.existsE i) (translateSub language p _)

private theorem trInst {i} (p : Formula sig [i] F) (v : OpenTerm sig F i) :
    tr (p.instantiateTop v) = (tr p).instantiateTop v := translateSub language p _

private theorem closedContext (V : SortContext sig) (p : Sentence sig) :
    tr (Formula.fromSentence (free := V) p) = Formula.fromSentence (free := V) (tr p) := by
  cases V with
  | nil => simp [Formula.fromSentence,Renaming.emptyFree]
  | cons _ _ => exact trRename p VariableRenaming.empty

private theorem logical (rule : HilbertBaseAxiom sig a) : Proven allow (tr a) := by
  cases rule with
  | implication_distribution a b c => exact ax (.implication_distribution (tr a) (tr b) (tr c))
  | self_implication a => exact ax (.self_implication (tr a))
  | weakening a b => exact ax (.weakening (tr a) (tr b))
  | contradiction a b => exact ax (.contradiction (tr a) (tr b))
  | classical a => exact ax (.classical (tr a))
  | explosion a b => exact ax (.explosion (tr a) (tr b))
  | case_analysis a b => exact ax (.case_analysis (tr a) (tr b))
  | truth_intro => exact ax (.truth_intro)
  | falsum_elimination a => exact ax (.falsum_elimination (tr a))
  | negation_intro a => exact ax (.negation_intro (tr a))
  | negation_elimination a => exact ax (.negation_elimination (tr a))
  | conjunction_intro a b => exact ax (.conjunction_intro (tr a) (tr b))
  | conjunction_elim_left a b => exact ax (.conjunction_elim_left (tr a) (tr b))
  | conjunction_elim_right a b => exact ax (.conjunction_elim_right (tr a) (tr b))
  | disjunction_intro_left a b => exact ax (.disjunction_intro_left (tr a) (tr b))
  | disjunction_intro_right a b => exact ax (.disjunction_intro_right (tr a) (tr b))
  | disjunction_elimination a b c => exact ax (.disjunction_elimination (tr a) (tr b) (tr c))
  | biconditional_intro a b => exact ax (.biconditional_intro (tr a) (tr b))
  | biconditional_elim_left a b => exact ax (.biconditional_elim_left (tr a) (tr b))
  | biconditional_elim_right a b => exact ax (.biconditional_elim_right (tr a) (tr b))
  | forall_specialization i p t =>
    change Proven allow (.imp (.forallE i (tr p)) (tr (p.instantiateTop t)))
    rw [trInst]
    exact ax (.forall_specialization ..)
  | forall_distribution i a b =>
    change Proven allow (.imp (tr _) (.imp (tr _) (tr _)))
    rw [trAll,trAll,trAll]
    exact ax (.forall_distribution ..)
  | vacuous_forall i p =>
    change Proven allow (.imp (tr p) (tr _))
    rw [trAll,trWeaken]
    exact ax (.vacuous_forall ..)
  | exists_introduction i p t =>
    change Proven allow (.imp (tr (p.instantiateTop t)) (.existsE i (tr p)))
    rw [trInst]
    exact ax (.exists_introduction ..)
  | exists_elimination i p q =>
    change Proven allow (.imp (tr _) (.imp (tr _) (tr q)))
    rw [trAll,trEx]
    change Proven allow (.imp ((Formula.imp (tr p) (tr (q.weakenFree i))).forallFreeTop i) _)
    rw [trWeaken]
    exact ax (.exists_elimination ..)
  | @equality_reflexivity i t =>
    cases i with
    | set => exact pointRefl _
    | num => exact ax (.equality_reflexivity t)
  | equality_substitution i x y p =>
    cases i with
    | set => exact substitution x y p
    | num =>
      change Proven allow (.imp (.equal x y) (.imp (tr (p.instantiateTop x)) (tr (p.instantiateTop y))))
      rw [trInst,trInst]
      exact ax (.equality_substitution N x y (tr p)) (by intro bad; cases bad)

open Item1ChallengeCompiler.Hilbert (occurs)

private theorem ext {V : SortContext sig} :
    Proven allow (tr (Formula.fromSentence (free := V) Item1NameAssignmentLogic.extensionalitySentence)) := by
  let a := tr (Formula.fromSentence (free := V) Item1NameAssignmentLogic.extensionalitySentence)
  have general {H} {i : sig.SortSymbol} (p : Formula sig [i] H)
      (d : Proven allow (p.openBoundTop i)) : Proven allow (.forallE i p) := by
    rw [← Formula.forallFreeTop_openBoundTop]
    exact gen d
  cases V <;> apply general <;> apply general <;> exact pureId _

private theorem theoryLeaf {V : SortContext sig} {s : Sentence sig} (law : Z2 s)
    (keep : s ≠ Item1NameAssignmentLogic.extensionalitySentence → allow (tr s)) :
    Proven allow (tr (Formula.fromSentence (free := V) s)) := by
  classical
  by_cases same : s = Item1NameAssignmentLogic.extensionalitySentence
  · subst s; exact ext
  · rw [closedContext]
    have inTheory : Z2 (tr s) := by
      cases law with
      | extensionality => exact False.elim (same rfl)
      | comprehension p =>
        rw [show tr _ = _ from translateClose language (Item1Comprehension.comprehension language.toMembership p),
          Item1GradedEquality.comprehension]
        exact .comprehension (tr p)
      | nonzero => exact .nonzero
      | injective => exact .injective
      | predecessor => exact .predecessor
      | addZero => exact .addZero
      | addSucc => exact .addSucc
      | mulZero => exact .mulZero
      | mulSucc => exact .mulSucc
      | induction => exact .induction
    exact ⟨.theory_axiom inTheory,keep same⟩

/-- A proof of the translated conclusion can use the translated nonlogical
leaves of D. Extensionality has become a logical theorem. Every logical
leaf of the output avoids substitution at the set sort. -/
theorem normalize (d : HilbertDerivation Z2 F a)
    (keep : ∀ s, occurs s d → s ≠ Item1NameAssignmentLogic.extensionalitySentence → allow (tr s)) :
    Proven allow (tr a) := by
  induction d with
  | logical_axiom rule => exact logical rule
  | theory_axiom law => exact theoryLeaf law (keep _ rfl)
  | modus_ponens _ _ minor major =>
    exact mp (major fun s hs => keep s (.inr hs)) (minor fun s hs => keep s (.inl hs))
  | forall_generalization _ ih => rw [trAll]; exact gen (ih keep)
  | free_substitution τ _ ih =>
    unfold Formula.substituteFree
    rw [show tr _ = _ from translateSub language _ (Substitution.free_map τ)]
    obtain ⟨t,p⟩ := ih keep
    exact ⟨.free_substitution τ t,p⟩
  | free_strengthening _ ih =>
    have p := ih keep
    rw [trWeaken] at p
    obtain ⟨t,q⟩ := p
    exact ⟨.free_strengthening t,q⟩

end Item1SetTransportTranslation
