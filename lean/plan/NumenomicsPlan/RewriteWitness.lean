import NumenomicsPlan.InferencePlan

/-!
# `NumenomicsPlan.RewriteWitness` — Phase-Ordered Rewrite & Lowering Trace Soundness

Proves soundness of offline trace checking (`NumenomicsPlan.checkTrace`) with 0% search or
cost-modeling in the Lean TCB and zero Byzantine tamper-proofing overhead:

1. **`checkTrace_sound`:** If `checkTrace trace = .ok norms`, then
   `checkRewrite trace.initial trace.final = .ok norms`.
2. **`checkTrace_lowering_matches_final`:** Because `checkTrace` enforces strict
   rewrite-before-lowering phase order, every `ElideInteriorLogProb` and `PlateBatch` step
   targets an actual `Hmc` `Sample` node in `trace.final` itself with `1 ≤ batch_width ≤ n_chains`.
3. **`checkTrace_estimands_sound`:** Composes `checkTrace_sound` directly with
   `NumenomicsPlan.checkRewrite_sound`.
4. **`checkArenaStep_disjoint_sound` & `checkArenaStep_writeWrite_disjoint_sound`:**
   Every `ArenaReuse` step passing `checkArenaStep` satisfies both write/read preservation
   (`arena_disjoint_write_sound`) and pairwise write/write disjointness + commutativity
   (`arena_disjoint_writes_comm`).
5. **Kernel-verified accidental-drift rejections** including `TRACE_BATCH_WIDTH_OUT_OF_RANGE`,
   `TRACE_REWRITE_AFTER_LOWERING`, `TRACE_ARENA_MOVED_BUFFER`, `TRACE_ARENA_CLOBBERED_READ`,
   `TRACE_ARENA_WRITE_CONFLICT`, `TRACE_ELIDE_LP_REQUIRES_HMC`, `TRACE_STATE_DEPENDENT_GUARD`,
   `TRACE_UNPROVED_DOMAIN_GUARD`, `TRACE_HOIST_THETA_DEPENDENT`, `TRACE_NOOP_REWRITE`, and
   `TRACE_FINAL_MISMATCH`.

All theorems have zero `sorry` and strictly standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section

namespace NumenomicsPlan.RewriteWitness

open NumenomicsPlan

private lemma checkRewrite_parts {p q : InferencePlan} {norms : Array NormalizedOutput}
    (h : checkRewrite p q = .ok norms) :
    ∃ infosP infosQ,
      checkPlan p = .ok infosP ∧
      checkPlan q = .ok infosQ ∧
      normalizeOutputs infosP p.outputs = .ok norms ∧
      normalizeOutputs infosQ q.outputs = .ok norms := by
  unfold checkRewrite at h
  simp only [bind, Except.bind] at h
  cases hp : checkPlan p with
  | error e => simp [hp] at h
  | ok infosP =>
    simp only [hp] at h
    cases hq : checkPlan q with
    | error e => simp [hq] at h
    | ok infosQ =>
      simp only [hq] at h
      cases hnp : normalizeOutputs infosP p.outputs with
      | error e => simp [hnp] at h
      | ok np =>
        simp only [hnp] at h
        cases hnq : normalizeOutputs infosQ q.outputs with
        | error e => simp [hnq] at h
        | ok nq =>
          simp only [hnq] at h
          split_ifs at h with heq
          cases h
          have hne : np = norms := by simpa using heq
          exact ⟨infosP, infosQ, rfl, rfl, by rw [hnp, hne], hnq⟩

private lemma checkTraceStep_preserves_norm {stepIdx : Nat}
    {st st' : TraceState} {step : TraceStep}
    (hcurCheck : checkPlan st.plan = .ok st.infos)
    (hstep : checkTraceStep stepIdx st step = .ok st') :
    checkPlan st'.plan = .ok st'.infos ∧
    (st.lowered = true → st'.lowered = true ∧ st'.plan = st.plan ∧ st'.infos = st.infos) ∧
    (∀ norms, normalizeOutputs st'.infos st'.plan.outputs = .ok norms →
      normalizeOutputs st.infos st.plan.outputs = .ok norms) := by
  cases step with
  | eliminate after =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · rename_i hlow
      split at hstep
      · cases hstep
      · cases hr : checkRewrite st.plan after with
        | error e => simp [hr] at hstep
        | ok normsR =>
          simp only [hr] at hstep
          split at hstep
          · cases hstep
          · cases ha : checkPlan after with
            | error e => simp [ha] at hstep
            | ok afterInfos =>
              simp only [ha, Except.ok.injEq] at hstep
              subst hstep
              obtain ⟨iP, iQ, hP, hQ, hNP, hNQ⟩ := checkRewrite_parts hr
              have hEqP : iP = st.infos := by have := hP.symm.trans hcurCheck; cases this; rfl
              have hEqQ : iQ = afterInfos := by have := hQ.symm.trans ha; cases this; rfl
              subst hEqP; subst hEqQ
              refine ⟨ha, fun h => (hlow h).elim, fun norms hN => ?_⟩
              have hEqN : normsR = norms := by have := hNQ.symm.trans hN; cases this; rfl
              rw [← hEqN]; exact hNP
  | shearCompose after =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · rename_i hlow
      split at hstep
      · cases hstep
      · cases hr : checkRewrite st.plan after with
        | error e => simp [hr] at hstep
        | ok normsR =>
          simp only [hr] at hstep
          cases ha : checkPlan after with
          | error e => simp [ha] at hstep
          | ok afterInfos =>
            simp only [ha] at hstep
            split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep
                obtain ⟨iP, iQ, hP, hQ, hNP, hNQ⟩ := checkRewrite_parts hr
                have hEqP : iP = st.infos := by have := hP.symm.trans hcurCheck; cases this; rfl
                have hEqQ : iQ = afterInfos := by have := hQ.symm.trans ha; cases this; rfl
                subst hEqP; subst hEqQ
                refine ⟨ha, fun h => (hlow h).elim, fun norms hN => ?_⟩
                have hEqN : normsR = norms := by have := hNQ.symm.trans hN; cases this; rfl
                rw [← hEqN]; exact hNP
  | bridgeInFrozenCoords after =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · rename_i hlow
      split at hstep
      · cases hstep
      · cases hr : checkRewrite st.plan after with
        | error e => simp [hr] at hstep
        | ok normsR =>
          simp only [hr] at hstep
          cases ha : checkPlan after with
          | error e => simp [ha] at hstep
          | ok afterInfos =>
            simp only [ha] at hstep
            split at hstep
            · cases hstep
            · split at hstep
              · cases hstep
              · cases hstep
                obtain ⟨iP, iQ, hP, hQ, hNP, hNQ⟩ := checkRewrite_parts hr
                have hEqP : iP = st.infos := by have := hP.symm.trans hcurCheck; cases this; rfl
                have hEqQ : iQ = afterInfos := by have := hQ.symm.trans ha; cases this; rfl
                subst hEqP; subst hEqQ
                refine ⟨ha, fun h => (hlow h).elim, fun norms hN => ?_⟩
                have hEqN : normsR = norms := by have := hNQ.symm.trans hN; cases this; rfl
                rw [← hEqN]; exact hNP
  | pruneDeadPushForward after =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · rename_i hlow
      split at hstep
      · cases hstep
      · cases hr : checkRewrite st.plan after with
        | error e => simp [hr] at hstep
        | ok normsR =>
          simp only [hr] at hstep
          split at hstep
          · cases hstep
          · cases ha : checkPlan after with
            | error e => simp [ha] at hstep
            | ok afterInfos =>
              simp only [ha] at hstep
              split at hstep
              · cases hstep
              · split at hstep
                · cases hstep
                · cases hstep
                  obtain ⟨iP, iQ, hP, hQ, hNP, hNQ⟩ := checkRewrite_parts hr
                  have hEqP : iP = st.infos := by have := hP.symm.trans hcurCheck; cases this; rfl
                  have hEqQ : iQ = afterInfos := by have := hQ.symm.trans ha; cases this; rfl
                  subst hEqP; subst hEqQ
                  refine ⟨ha, fun h => (hlow h).elim, fun norms hN => ?_⟩
                  have hEqN : normsR = norms := by have := hNQ.symm.trans hN; cases this; rfl
                  rw [← hEqN]; exact hNP
  | hoistInvariant nodeIdx kind =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · cases hget : st.infos[nodeIdx]? with
      | none => simp [hget] at hstep
      | some info =>
        simp only [hget] at hstep
        cases hm : info.asMeasureAt? nodeIdx with
        | none => simp [hm] at hstep
        | some _ =>
          simp only [hm] at hstep
          split at hstep
          · cases hstep
          · cases hstep
            exact ⟨hcurCheck, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h⟩
  | hoistPosGuard nodeIdx fam dataDom paramPos stateDep =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · cases hget : st.infos[nodeIdx]? with
      | none => simp [hget] at hstep
      | some info =>
        simp only [hget] at hstep
        cases hm : info.asMeasureAt? nodeIdx with
        | none => simp [hm] at hstep
        | some _ =>
          simp only [hm] at hstep
          split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · cases hstep
              exact ⟨hcurCheck, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h⟩
  | plateBatch sampleNode width layout =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · cases hget : st.plan.nodes[sampleNode]? with
      | none => simp [hget] at hstep
      | some nd =>
        simp only [hget] at hstep
        cases nd with
        | sample _ _ _ =>
          simp only at hstep
          split at hstep
          · cases hstep
          · split at hstep
            · cases hstep
            · cases hstep
              exact ⟨hcurCheck, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h⟩
        | target _ _ _ | eliminate _ _ _ _ _ | fitTransport _ _ _ | pullback _ _ _
        | pushForward _ _ | bridgeLogZ _ _ _ | basinEvidence _ _ _ _ => simp at hstep
  | elideInteriorLogProb sampleNode =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · cases hget : st.plan.nodes[sampleNode]? with
      | none => simp [hget] at hstep
      | some nd =>
        simp only [hget] at hstep
        cases nd with
        | sample _ _ k =>
          simp only at hstep
          split at hstep
          · cases hstep
          · cases hstep
            exact ⟨hcurCheck, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h⟩
        | target _ _ _ | eliminate _ _ _ _ _ | fitTransport _ _ _ | pullback _ _ _
        | pushForward _ _ | bridgeLogZ _ _ _ | basinEvidence _ _ _ _ => simp at hstep
  | hoistGuard sampleNode stateDep =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · cases hget : st.plan.nodes[sampleNode]? with
      | none => simp [hget] at hstep
      | some nd =>
        simp only [hget] at hstep
        cases nd with
        | sample _ _ _ =>
          simp only at hstep
          split at hstep
          · cases hstep
          · cases hstep
            exact ⟨hcurCheck, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h⟩
        | target _ _ _ | eliminate _ _ _ _ _ | fitTransport _ _ _ | pullback _ _ _
        | pushForward _ _ | bridgeLogZ _ _ _ | basinEvidence _ _ _ _ => simp at hstep
  | arenaReuse buffers reads writes =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · cases hmov : findMovedBuffer? st.liveWritten buffers.toList with
      | some moved => simp only [hmov] at hstep; cases hstep
      | none =>
        simp only [hmov] at hstep
        cases hclob : reads.toList.find? (fun r => st.clobbered.contains r) with
        | some bad => simp only [hclob] at hstep; cases hstep
        | none =>
          simp only [hclob, Except.ok.injEq] at hstep
          subst hstep
          exact ⟨hcurCheck, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h⟩
  | shareDiag drawsNode consumers =>
    simp only [checkTraceStep] at hstep
    split at hstep
    · cases hstep
    · cases hget : st.infos[drawsNode]? with
      | none => simp [hget] at hstep
      | some info =>
        simp only [hget] at hstep
        cases info with
        | draws _ _ _ _ _ _ _ _ _ _ =>
          simp only at hstep
          split at hstep
          · cases hstep
          · cases hstep
            exact ⟨hcurCheck, fun _ => ⟨rfl, rfl, rfl⟩, fun _ h => h⟩
        | baseMeasure _ _ _ | elimMeasure _ _ _ _ _ _ _ | pullbackMeasure _ _ _ _ _ _ _ _ _
        | transport _ _ _ _ | bridgeLogZ _ _ _ _ _ _ _ _ | basinEvidence _ _ _ _ _ _ _ _ _ => simp at hstep

private lemma checkTraceStepsPrefix_preserves_norm (steps : Array TraceStep)
    (init : TraceState) (hinit : checkPlan init.plan = .ok init.infos) :
    ∀ (k : Nat) (finSt : TraceState),
      checkTraceStepsPrefix steps init k = .ok finSt →
      checkPlan finSt.plan = .ok finSt.infos ∧
      (init.lowered = true → finSt.lowered = true ∧ finSt.plan = init.plan ∧ finSt.infos = init.infos) ∧
      (∀ norms, normalizeOutputs finSt.infos finSt.plan.outputs = .ok norms →
        normalizeOutputs init.infos init.plan.outputs = .ok norms)
  | 0, finSt, h => by
    simp only [checkTraceStepsPrefix, Except.ok.injEq] at h
    subst h
    exact ⟨hinit, fun hl => ⟨hl, rfl, rfl⟩, fun _ hn => hn⟩
  | k + 1, finSt, h => by
    simp only [checkTraceStepsPrefix, bind, Except.bind] at h
    cases hpref : checkTraceStepsPrefix steps init k with
    | error e => simp [hpref] at h
    | ok prevSt =>
      simp only [hpref] at h
      obtain ⟨hprevCheck, hprevLow, hprevNorm⟩ :=
        checkTraceStepsPrefix_preserves_norm steps init hinit k prevSt hpref
      cases hst : steps[k]? with
      | none =>
        simp only [hst, Except.ok.injEq] at h
        subst h
        exact ⟨hprevCheck, hprevLow, hprevNorm⟩
      | some step =>
        simp only [hst] at h
        obtain ⟨hcurCheck, hstepLow, hstepNorm⟩ := checkTraceStep_preserves_norm hprevCheck h
        refine ⟨hcurCheck, fun hl => ?_, fun norms hn => hprevNorm norms (hstepNorm norms hn)⟩
        obtain ⟨hpl, hpp, hpi⟩ := hprevLow hl
        obtain ⟨hfl, hfp, hfi⟩ := hstepLow hpl
        exact ⟨hfl, hfp.trans hpp, hfi.trans hpi⟩

private lemma checkTraceStepsPrefix_lowered_mono (steps : Array TraceStep) (init : TraceState) :
    ∀ {k m : Nat} {stK stM : TraceState},
      k ≤ m →
      checkTraceStepsPrefix steps init k = .ok stK →
      checkTraceStepsPrefix steps init m = .ok stM →
      checkPlan init.plan = .ok init.infos →
      stK.lowered = true →
      stM.lowered = true ∧ stM.plan = stK.plan ∧ stM.infos = stK.infos := by
  intro k m
  induction m with
  | zero =>
    intro stK stM hle hK hM _ hlow
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hle
    subst hk0
    rw [hK] at hM
    cases hM
    exact ⟨hlow, rfl, rfl⟩
  | succ m ih =>
    intro stK stM hle hK hM hinit hlow
    by_cases heq : k = m + 1
    · subst heq
      rw [hK] at hM
      cases hM
      exact ⟨hlow, rfl, rfl⟩
    · have hlt : k ≤ m := by omega
      simp only [checkTraceStepsPrefix, bind, Except.bind] at hM
      cases hpref : checkTraceStepsPrefix steps init m with
      | error e => simp [hpref] at hM
      | ok prevSt =>
        simp only [hpref] at hM
        obtain ⟨hpl, hpp, hpi⟩ := ih hlt hK hpref hinit hlow
        have hprevCheck := (checkTraceStepsPrefix_preserves_norm steps init hinit m prevSt hpref).1
        cases hst : steps[m]? with
        | none =>
          simp only [hst, Except.ok.injEq] at hM
          subst hM
          exact ⟨hpl, hpp, hpi⟩
        | some step =>
          simp only [hst] at hM
          obtain ⟨_, hstepLow, _⟩ := checkTraceStep_preserves_norm hprevCheck hM
          obtain ⟨hfl, hfp, hfi⟩ := hstepLow hpl
          exact ⟨hfl, hfp.trans hpp, hfi.trans hpi⟩

private lemma checkPlan_eq_of_semEq {a b : InferencePlan} (heq : planSemEq a b = true) :
    checkPlan a = checkPlan b := by
  unfold planSemEq at heq
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  obtain ⟨⟨hs, hn⟩, ho⟩ := heq
  unfold checkPlan checkPlanConsistency checkTargetConsistencyPrefix
  rw [hs, hn, ho]

/-- **Main Rewrite-Trace Soundness Theorem (`checkTrace_sound`):**
If `checkTrace trace = .ok norms`, then `checkRewrite trace.initial trace.final = .ok norms`. -/
theorem checkTrace_sound {trace : RewriteTrace} {norms : Array NormalizedOutput}
    (htrace : checkTrace trace = .ok norms) :
    checkRewrite trace.initial trace.final = .ok norms := by
  unfold checkTrace at htrace
  by_cases hs : (trace.schema != expectedTraceSchema) = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at htrace
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at htrace
    cases hinit : checkPlan trace.initial with
    | error e => simp [hinit, throw, throwThe, MonadExceptOf.throw] at htrace
    | ok initInfos =>
      simp only [hinit] at htrace
      set initSt : TraceState := {
        plan := trace.initial, infos := initInfos, lowered := false,
        liveWritten := [], clobbered := []
      }
      cases hsteps : checkTraceStepsPrefix trace.steps initSt trace.steps.size with
      | error e => simp [hsteps] at htrace
      | ok finSt =>
        simp only [hsteps] at htrace
        by_cases hsem : (!planSemEq finSt.plan trace.final) = true
        · simp [hsem, throw, throwThe, MonadExceptOf.throw] at htrace
        · simp only [Bool.not_eq_true, Bool.not_eq_false'] at hsem
          simp only [hsem, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htrace
          cases hfin : checkPlan trace.final with
          | error e => simp [hfin, throw, throwThe, MonadExceptOf.throw] at htrace
          | ok finInfos =>
            simp only [hfin] at htrace
            cases hnorm : normalizeOutputs finSt.infos finSt.plan.outputs with
            | error e => simp [hnorm, throw, throwThe, MonadExceptOf.throw] at htrace
            | ok normsC =>
              simp only [hnorm, Except.ok.injEq] at htrace
              subst htrace
              obtain ⟨hcurCheck, _, hcurToInit⟩ :=
                checkTraceStepsPrefix_preserves_norm trace.steps initSt hinit
                  trace.steps.size finSt hsteps
              have hInitNorm := hcurToInit normsC hnorm
              dsimp only [initSt] at hInitNorm
              have hPlanEq : checkPlan finSt.plan = checkPlan trace.final :=
                checkPlan_eq_of_semEq hsem
              have hInfosEq : finSt.infos = finInfos := by
                have := hcurCheck.symm.trans (hPlanEq.trans hfin); cases this; rfl
              have hOutEq : finSt.plan.outputs = trace.final.outputs := by
                unfold planSemEq at hsem
                simp only [Bool.and_eq_true, beq_iff_eq] at hsem
                exact hsem.2
              unfold checkRewrite
              simp only [hinit, hfin, hInitNorm, bind, Except.bind]
              rw [← hInfosEq, ← hOutEq, hnorm]
              simp

/-- **Phase-Order Lowering Guarantee (`checkTrace_lowering_matches_final`):**
Every `ElideInteriorLogProb` and `PlateBatch` step inside an accepted trace targets an
actual `Hmc` `Sample` node in `trace.final` itself with `0 < w ∧ w ≤ nChains`. -/
theorem checkTrace_lowering_matches_final {trace : RewriteTrace} {norms : Array NormalizedOutput}
    (htrace : checkTrace trace = .ok norms) {j : Nat} (hj : j < trace.steps.size) :
    (∀ s, trace.steps[j]? = some (.elideInteriorLogProb s) →
      ∃ m nChains, trace.final.nodes[s]? = some (.sample m nChains .hmc)) ∧
    (∀ s w lay, trace.steps[j]? = some (.plateBatch s w lay) →
      ∃ m nChains, trace.final.nodes[s]? = some (.sample m nChains .hmc) ∧ 0 < w ∧ w ≤ nChains) := by
  unfold checkTrace at htrace
  by_cases hs : (trace.schema != expectedTraceSchema) = true
  · simp [hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at htrace
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at htrace
    cases hinit : checkPlan trace.initial with
    | error e => simp [hinit, throw, throwThe, MonadExceptOf.throw] at htrace
    | ok initInfos =>
      simp only [hinit] at htrace
      set initSt : TraceState := {
        plan := trace.initial, infos := initInfos, lowered := false,
        liveWritten := [], clobbered := []
      }
      cases hsteps : checkTraceStepsPrefix trace.steps initSt trace.steps.size with
      | error e => simp [hsteps] at htrace
      | ok finSt =>
        simp only [hsteps] at htrace
        by_cases hsem : (!planSemEq finSt.plan trace.final) = true
        · simp [hsem, throw, throwThe, MonadExceptOf.throw] at htrace
        · simp only [Bool.not_eq_true, Bool.not_eq_false'] at hsem
          have hfinNodes : finSt.plan.nodes = trace.final.nodes := by
            unfold planSemEq at hsem
            simp only [Bool.and_eq_true, beq_iff_eq] at hsem
            exact hsem.1.2
          have hex : ∀ m ≤ trace.steps.size, ∃ stM, checkTraceStepsPrefix trace.steps initSt m = .ok stM := by
            intro m hm
            have hdesc : ∀ d, ∀ n, n + d = trace.steps.size →
                ∃ stN, checkTraceStepsPrefix trace.steps initSt n = .ok stN := by
              intro d
              induction d with
              | zero =>
                intro n hn
                simp only [Nat.add_zero] at hn
                subst hn
                exact ⟨finSt, hsteps⟩
              | succ d ih =>
                intro n hn
                obtain ⟨stN1, hN1⟩ := ih (n + 1) (by omega)
                simp only [checkTraceStepsPrefix, bind, Except.bind] at hN1
                cases hprev : checkTraceStepsPrefix trace.steps initSt n with
                | error e => simp [hprev] at hN1
                | ok stN => exact ⟨stN, rfl⟩
            exact hdesc (trace.steps.size - m) m (by omega)
          obtain ⟨stJ, hJ⟩ := hex j (Nat.le_of_lt hj)
          obtain ⟨stJ1, hJ1⟩ := hex (j + 1) hj
          have hstepJ : checkTraceStep j stJ (trace.steps[j]'hj) = .ok stJ1 := by
            simp only [checkTraceStepsPrefix, bind, Except.bind, hJ,
              Array.getElem?_eq_getElem hj] at hJ1
            exact hJ1
          constructor
          · intro s hsj
            rw [Array.getElem?_eq_getElem hj, Option.some.injEq] at hsj
            rw [hsj] at hstepJ
            simp only [checkTraceStep] at hstepJ
            split at hstepJ
            · cases hstepJ
            · cases hnd : stJ.plan.nodes[s]? with
              | none => simp [hnd] at hstepJ
              | some nd =>
                simp only [hnd] at hstepJ
                cases nd with
                | sample m nChains k =>
                  simp only at hstepJ
                  split at hstepJ
                  · cases hstepJ
                  · rename_i hk
                    cases hstepJ
                    have hkeq : k = .hmc := by simpa [bne_iff_ne] using hk
                    subst hkeq
                    have ⟨_, hplanEq, _⟩ := checkTraceStepsPrefix_lowered_mono trace.steps initSt
                      hj hJ1 hsteps hinit rfl
                    rw [← hfinNodes, hplanEq]
                    exact ⟨m, nChains, hnd⟩
                | target _ _ _ | eliminate _ _ _ _ _ | fitTransport _ _ _ | pullback _ _ _
                | pushForward _ _ | bridgeLogZ _ _ _ | basinEvidence _ _ _ _ => simp at hstepJ
          · intro s w lay hsj
            rw [Array.getElem?_eq_getElem hj, Option.some.injEq] at hsj
            rw [hsj] at hstepJ
            simp only [checkTraceStep] at hstepJ
            split at hstepJ
            · cases hstepJ
            · cases hnd : stJ.plan.nodes[s]? with
              | none => simp [hnd] at hstepJ
              | some nd =>
                simp only [hnd] at hstepJ
                cases nd with
                | sample m nChains k =>
                  simp only at hstepJ
                  split at hstepJ
                  · cases hstepJ
                  · rename_i hk
                    split at hstepJ
                    · cases hstepJ
                    · rename_i hw
                      cases hstepJ
                      have hkeq : k = .hmc := by simpa [bne_iff_ne] using hk
                      subst hkeq
                      have hwb : 0 < w ∧ w ≤ nChains := by
                        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hw
                        omega
                      have ⟨_, hplanEq, _⟩ := checkTraceStepsPrefix_lowered_mono trace.steps initSt
                        hj hJ1 hsteps hinit rfl
                      rw [← hfinNodes, hplanEq]
                      exact ⟨m, nChains, hnd, hwb.1, hwb.2⟩
                | target _ _ _ | eliminate _ _ _ _ _ | fitTransport _ _ _ | pullback _ _ _
                | pushForward _ _ | bridgeLogZ _ _ _ | basinEvidence _ _ _ _ => simp at hstepJ

/-- End-to-end measure-theoretic soundness of `checkTrace`. -/
theorem checkTrace_estimands_sound {envI envF : PlanEnv} {trace : RewriteTrace}
    {norms : Array NormalizedOutput}
    (htrace : checkTrace trace = .ok norms)
    (hrealI : Realizes envI trace.initial)
    (hrealF : Realizes envF trace.final)
    (hagree : TargetsAgree envI trace.initial envF trace.final) :
    trace.initial.outputs.size = norms.size ∧
    trace.final.outputs.size = norms.size ∧
    ∀ (k : Nat) (hk : k < norms.size),
      ∃ (oI oF : Nat),
        trace.initial.outputs[k]? = some oI ∧
        trace.final.outputs[k]? = some oF ∧
        OutputEstimandsMatch envI oI envF oF (norms[k]'hk) :=
  checkRewrite_sound (checkTrace_sound htrace) hrealI hrealF hagree

/-- Write/read disjointness soundness of verified `ArenaReuse` steps (`checkArenaStep_disjoint_sound`). -/
theorem checkArenaStep_disjoint_sound {buffers : Array ArenaBuffer} {reads writes : Array String}
    (hchk : checkArenaStep buffers reads writes = true)
    {rName wName : String} {rBuf wBuf : ArenaBuffer}
    (hrMem : rName ∈ reads.toList) (hwMem : wName ∈ writes.toList)
    (hrFind : findBuffer? buffers.toList rName = some rBuf)
    (hwFind : findBuffer? buffers.toList wName = some wBuf) :
    slicesDisjoint wBuf rBuf = true ∧
    ∀ {α : Type} (mem : Nat → α) (vals : Fin wBuf.len → α),
      readSlice (writeSlice mem wBuf vals) rBuf = readSlice mem rBuf := by
  unfold checkArenaStep at hchk
  cases hrM : reads.toList.mapM (findBuffer? buffers.toList) with
  | none => simp [hrM] at hchk
  | some rBufs =>
    cases hwM : writes.toList.mapM (findBuffer? buffers.toList) with
    | none => simp [hrM, hwM] at hchk
    | some wBufs =>
      simp only [hrM, hwM, Bool.and_eq_true] at hchk
      have hmap_mem : ∀ {l : List String} {bs : List ArenaBuffer} {s : String} {b : ArenaBuffer},
          l.mapM (findBuffer? buffers.toList) = some bs →
          s ∈ l →
          findBuffer? buffers.toList s = some b →
          b ∈ bs := by
        intro l bs s b hm hs hfd
        induction l generalizing bs with
        | nil => cases hs
        | cons x xs ih =>
          simp only [List.mapM_cons, bind, Option.bind] at hm
          cases hx : findBuffer? buffers.toList x with
          | none => simp [hx] at hm
          | some bx =>
            simp only [hx] at hm
            cases hxs : xs.mapM (findBuffer? buffers.toList) with
            | none => simp [hxs] at hm
            | some bxs =>
              simp only [hxs, pure, Option.some.injEq] at hm
              subst hm
              rcases List.mem_cons.mp hs with rfl | hmem
              · rw [hfd] at hx
                cases Option.some.inj hx
                exact List.mem_cons_self
              · exact List.mem_cons_of_mem bx (ih hxs hmem)
      have hrIn : rBuf ∈ rBufs := hmap_mem hrM hrMem hrFind
      have hwIn : wBuf ∈ wBufs := hmap_mem hwM hwMem hwFind
      have hdisj : slicesDisjoint wBuf rBuf = true :=
        List.all_eq_true.mp (List.all_eq_true.mp hchk.2 wBuf hwIn) rBuf hrIn
      exact ⟨hdisj, fun mem vals => arena_disjoint_write_sound mem wBuf rBuf vals hdisj⟩

private lemma allPairwiseDisjoint_getElem {bs : List ArenaBuffer}
    (h : allPairwiseDisjoint bs = true) {i j : Nat}
    (hi : i < bs.length) (hj : j < bs.length) (hlt : i < j) :
    slicesDisjoint (bs[i]'hi) (bs[j]'hj) = true := by
  induction bs generalizing i j with
  | nil => cases hi
  | cons b tl ih =>
    simp only [allPairwiseDisjoint, Bool.and_eq_true] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
        exact List.all_eq_true.mp h.1 (tl[j']'hj') (List.getElem_mem hj')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (Nat.lt_of_succ_lt_succ hlt)

private lemma mapM_length_and_getElem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = some bs →
      bs.length = l.length ∧
      ∀ (i : Nat) (hi : i < l.length) (hb : i < bs.length), f (l[i]'hi) = some (bs[i]'hb)
  | [], bs, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | x :: xs, bs, h => by
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some bx =>
      simp only [hx] at h
      cases hxs : xs.mapM f with
      | none => simp [hxs] at h
      | some bxs =>
        simp only [hxs, pure, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := mapM_length_and_getElem hxs
        refine ⟨by simp [hlen], fun i hi hb => ?_⟩
        cases i with
        | zero => simpa using hx
        | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hb)

/-- Write/write disjointness and commutativity soundness of verified `ArenaReuse` steps:
distinct write positions `i < j` resolve to strictly disjoint slices whose writes commute
under `writeSlice` (`arena_disjoint_writes_comm`). -/
theorem checkArenaStep_writeWrite_disjoint_sound {buffers : Array ArenaBuffer}
    {reads writes : Array String}
    (hchk : checkArenaStep buffers reads writes = true)
    {i j : Nat} (hi : i < writes.size) (hj : j < writes.size) (hlt : i < j)
    {w₁ w₂ : ArenaBuffer}
    (hf₁ : findBuffer? buffers.toList (writes[i]'hi) = some w₁)
    (hf₂ : findBuffer? buffers.toList (writes[j]'hj) = some w₂) :
    slicesDisjoint w₁ w₂ = true ∧
    ∀ {α : Type} (mem : Nat → α) (v₁ : Fin w₁.len → α) (v₂ : Fin w₂.len → α),
      writeSlice (writeSlice mem w₁ v₁) w₂ v₂ = writeSlice (writeSlice mem w₂ v₂) w₁ v₁ := by
  unfold checkArenaStep at hchk
  cases hrM : reads.toList.mapM (findBuffer? buffers.toList) with
  | none => simp [hrM] at hchk
  | some rBufs =>
    cases hwM : writes.toList.mapM (findBuffer? buffers.toList) with
    | none => simp [hrM, hwM] at hchk
    | some wBufs =>
      simp only [hrM, hwM, Bool.and_eq_true] at hchk
      have hpw : allPairwiseDisjoint wBufs = true := hchk.1.2
      obtain ⟨hlen, hget⟩ := mapM_length_and_getElem hwM
      have hiL : i < writes.toList.length := by simpa using hi
      have hjL : j < writes.toList.length := by simpa using hj
      have hiB : i < wBufs.length := hlen.symm ▸ hiL
      have hjB : j < wBufs.length := hlen.symm ▸ hjL
      have h1 := hget i hiL hiB
      have h2 := hget j hjL hjB
      rw [Array.getElem_toList] at h1 h2
      rw [hf₁] at h1; rw [hf₂] at h2
      have hw1 : wBufs[i]'hiB = w₁ := (Option.some.inj h1).symm
      have hw2 : wBufs[j]'hjB = w₂ := (Option.some.inj h2).symm
      have hdisj : slicesDisjoint w₁ w₂ = true := by
        rw [← hw1, ← hw2]
        exact allPairwiseDisjoint_getElem hpw hiB hjB hlt
      exact ⟨hdisj, fun mem v₁ v₂ => arena_disjoint_writes_comm mem w₁ w₂ v₁ v₂ hdisj⟩

/-! ## Concrete Multi-Step Trace & Accidental-Drift Rejection Witnesses -/

def canonicalTraceMidBridge : InferencePlan where
  schema := expectedSchema
  nodes := #[
    .target "std_normal_2d" 2 .exactNorm,
    .fitTransport 0 .groupWhitening true,
    .pullback 0 1 true,
    .fitTransport 2 .affineWhitening true,
    .pullback 2 3 true,
    .fitTransport 4 .quadraticShear true,
    .pullback 4 5 true,
    .sample 6 4 .hmc,
    .pushForward 7 5,
    .pushForward 8 3,
    .pushForward 9 1,
    .bridgeLogZ 6 7 .exactNorm,
    .basinEvidence 6 7 .one .pilotFrozen,
    .basinEvidence 6 7 .indepChains .pilotFrozen
  ]
  outputs := #[11, 12, 13]

def canonicalTraceInit2Layer : InferencePlan where
  schema := expectedSchema
  nodes := #[
    .target "std_normal_2d" 2 .exactNorm,
    .fitTransport 0 .groupWhitening true,
    .pullback 0 1 true,
    .fitTransport 2 .affineWhitening true,
    .pullback 2 3 true,
    .sample 4 4 .hmc,
    .pushForward 5 3,
    .pushForward 6 1,
    .bridgeLogZ 0 7 .exactNorm,
    .basinEvidence 0 7 .one .pilotFrozen,
    .basinEvidence 0 7 .indepChains .pilotFrozen
  ]
  outputs := #[8, 9, 10]

def canonicalGoodTrace : RewriteTrace where
  schema := expectedTraceSchema
  initial := canonicalTraceInit2Layer
  steps := #[
    .shearCompose canonicalNestedBefore,
    .bridgeInFrozenCoords canonicalTraceMidBridge,
    .pruneDeadPushForward canonicalNestedAfter,
    .hoistInvariant 0 .stageDataConst,
    .hoistPosGuard 0 .studentT true true false,
    .plateBatch 7 4 .soA,
    .elideInteriorLogProb 7,
    .hoistGuard 7 false,
    .arenaReuse
      #[{ name := "z_prop", offset := 0, len := 64 },
        { name := "p_prop", offset := 64, len := 64 },
        { name := "grad_z", offset := 128, len := 64 }]
      #["z_prop"] #["grad_z"],
    .shareDiag 7 #["Rhat", "BulkEss"]
  ]
  final := canonicalNestedAfter

theorem canonicalTrace_accepted :
    (checkTrace canonicalGoodTrace).isOk = true := by decide

theorem trace_elideLp_walnuts_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := { schema := expectedSchema, nodes := #[.target "t" 4, .sample 0 4 .adaptiveWalnuts, .bridgeLogZ 0 1], outputs := #[2] }
      steps := #[.elideInteriorLogProb 1]
      final := { schema := expectedSchema, nodes := #[.target "t" 4, .sample 0 4 .adaptiveWalnuts, .bridgeLogZ 0 1], outputs := #[2] }
    } = .error (.elideLogProbRequiresHmc 0 1 .adaptiveWalnuts) := by decide

theorem trace_stateDependentGuard_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedAfter
      steps := #[.hoistGuard 7 true]
      final := canonicalNestedAfter
    } = .error (.stateDependentGuard 0 7) := by decide

theorem trace_unprovedPosGuard_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedAfter
      steps := #[.hoistPosGuard 0 .gamma false true false]
      final := canonicalNestedAfter
    } = .error (.unprovedPosGuard 0 0 .gamma) := by decide

theorem trace_hoistThetaDependent_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedAfter
      steps := #[.hoistInvariant 0 .thetaDependent]
      final := canonicalNestedAfter
    } = .error (.hoistThetaDependent 0 0) := by decide

theorem trace_arenaConflict_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedAfter
      steps := #[.arenaReuse
        #[{ name := "z_prop", offset := 0, len := 64 },
          { name := "grad_z", offset := 32, len := 64 }]
        #["z_prop"] #["grad_z"]]
      final := canonicalNestedAfter
    } = .error (.arenaWriteConflict 0) := by decide

theorem trace_movedBuffer_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedAfter
      steps := #[
        .arenaReuse #[{ name := "a", offset := 0, len := 8 }] #[] #["a"],
        .arenaReuse #[{ name := "a", offset := 16, len := 8 }, { name := "b", offset := 32, len := 8 }] #["a"] #["b"]
      ]
      final := canonicalNestedAfter
    } = .error (.arenaMovedBuffer 1 "a") := by decide

theorem trace_arenaTwoStepClobber_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedAfter
      steps := #[
        .arenaReuse #[{ name := "a", offset := 0, len := 8 }] #[] #["a"],
        .arenaReuse #[{ name := "b", offset := 0, len := 8 }] #[] #["b"],
        .arenaReuse #[{ name := "a", offset := 0, len := 8 }, { name := "c", offset := 8, len := 8 }]
          #["a"] #["c"]
      ]
      final := canonicalNestedAfter
    } = .error (.arenaClobberedRead 2 "a") := by decide

theorem trace_batchWidthOob_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedAfter
      steps := #[.plateBatch 7 999 .soA]
      final := canonicalNestedAfter
    } = .error (.batchWidthOutOfRange 0 7 999 4) := by decide

theorem trace_rewriteAfterLowering_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedAfter
      steps := #[
        .elideInteriorLogProb 7,
        .shearCompose { canonicalNestedAfter with
          nodes := canonicalNestedAfter.nodes.set! 7 (.sample 6 4 .adaptiveWalnuts) }
      ]
      final := { canonicalNestedAfter with
        nodes := canonicalNestedAfter.nodes.set! 7 (.sample 6 4 .adaptiveWalnuts) }
    } = .error (.rewriteAfterLowering 1 "ShearCompose") := by decide

theorem trace_noopShear_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedBefore
      steps := #[.shearCompose canonicalNestedBefore]
      final := canonicalNestedBefore
    } = .error (.noopRewrite 0 "ShearCompose") := by decide

theorem trace_finalMismatch_rejected :
    checkTrace {
      schema := expectedTraceSchema
      initial := canonicalNestedBefore
      steps := #[.bridgeInFrozenCoords canonicalTraceMidBridge]
      final := canonicalNestedAfter
    } = .error .finalPlanMismatch := by decide

end NumenomicsPlan.RewriteWitness
