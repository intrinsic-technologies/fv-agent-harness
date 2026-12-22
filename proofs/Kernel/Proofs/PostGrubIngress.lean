import Kernel.Proofs.NetworkConfig

namespace Kernel.Proofs.Direct
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PacketFilter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace PostGrub

private abbrev Frames := Nat → Option ByteArray
private abbrev replaceRx (e : PlatformEnv) (rx : Frames) : PlatformEnv :=
  { e with rxFrames := rx }

private abbrev shifted (e : PlatformEnv) (s : GrubBoot.State) :=
  e.shift s.index s.cpu.oracle

private abbrev actual (e : PlatformEnv) (s : GrubBoot.State) (dev : BootNic) : PlatformState :=
  { cpu := { s.cpu with external := dev.ram }, nic := dev.nic,
    stepNum := s.index, tsc := e.clock.sample s.index }

variable {art : KernelArtifact} {w : InitialWorld} {s : GrubBoot.State}
  {e : PlatformEnv} {sig : SignalSchedule} {b m : PlatformState} {k : Nat}

private theorem run_rx (e : PlatformEnv) (rx : Frames) (h : GrubBoot.Hardware)
    (sig : SignalSchedule) (start : GrubBoot.State) (n : Nat) :
    GrubBoot.run (replaceRx e rx) h sig start n = GrubBoot.run e h sig start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [GrubBoot.run, GrubBoot.run, ih]
    rfl

section
open Kernel.Spec.Ena

private theorem scratch {cfg : Ena.Config} {r : Ram} (t : Ena.Step cfg r) (w : RxWrite) :
    (writeRxBuffer t w).nic = t.nic := by
  simp only [writeRxBuffer, Id.run, pure]
  split
  · rfl
  · split
    · split
      · split
        · rfl
        · change (List.foldl _ t (_ : List Nat)).nic = t.nic
          apply List.foldlRecOn (motive := fun u : Ena.Step cfg r => u.nic = t.nic) _ _ rfl
          intro u hu _ _
          exact hu
      · rfl
    · rfl

private theorem silent_nic (nic : NicState) (ram : Ram) (cursor : Nat) (input : Ena.Input) :
    (nic.deliverAsyncRx ram none cursor input).1 = nic := by
  let initial : Ena.Step nic.cfg ram := { nic := nic.dev, ram, replayed := rfl }
  have same : (input.rxWrites.foldl writeRxBuffer initial).nic = nic.dev := by
    apply List.foldlRecOn (motive := fun t : Ena.Step nic.cfg ram => t.nic = nic.dev) _ _ rfl
    intro t ht w _
    exact (scratch t w).trans ht
  exact congrArg (NicState.mk nic.cfg) same

end

private def resultState : PlatformStepResult → PlatformState
  | .next x _ | .halted x | .failed _ x => x

private theorem step_rx (e : PlatformEnv) (rx : Frames) (x : PlatformState) :
    let y := resultState (Platform.step e x)
    let z := resultState (Platform.step (replaceRx e rx) x)
    x.stepNum ≤ y.stepNum ∧
    ((x.stepNum < y.stepNum → rx x.stepNum = e.rxFrames x.stepNum) → z = y) ∧
    (rx x.stepNum = none →
      postIoNic e x = if x.stepNum < z.stepNum then some z.nic else none) := by
  letI : Bindings := mkStepBindings e.staticBindings x.tsc
  simp only [Platform.step, postIoNic, retiredMemory,
    show cpuStep (replaceRx e rx) x = cpuStep e x from rfl]
  generalize cpuStep e x = p
  rcases p with ⟨_ | (c | ⟨_ | _,_⟩ | _),_⟩
  all_goals try exact ⟨Nat.le_refl _, fun _ => rfl, fun _ => (ite_eq_right (Nat.lt_irrefl _)).symm⟩
  refine ⟨Nat.le_succ _, ?_, ?_⟩
  · intro h
    have eq := h (Nat.lt_succ_self _)
    simp only [retire, resultState, tscAfter, replaceRx, eq]
  · intro h
    simp only [retire, resultState, replaceRx, h, Nat.lt_succ_self, ite_true,
      Option.map_some, silent_nic]

private theorem trace_succ (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) :
    traceWith e sig b (k + 1) = resultState (Platform.step e (steppedWith e sig b k)) := by
  change (runWith e sig b (k + 1)).1 =
    resultState (Platform.step e (raiseSignal (sig k) (runWith e sig b k).1))
  rw [runWith_succ]
  generalize runWith e sig b k = p
  obtain ⟨x, obs⟩ := p
  dsimp only
  cases Platform.step e (raiseSignal (sig k) x) <;> rfl

private theorem stepped_num (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k : Nat) :
    (steppedWith e sig b k).stepNum = (traceWith e sig b k).stepNum := by
  change (raiseSignal (sig k) (traceWith e sig b k)).stepNum = _
  cases sig k <;> rfl

private theorem before (rx : Frames)
    (same : ∀ i < (traceWith e sig b k).stepNum, rx i = e.rxFrames i) :
    traceWith (replaceRx e rx) sig b k = traceWith e sig b k ∧
    (CoveredPrefix e sig b (k + 1) → CoveredPrefix (replaceRx e rx) sig b (k + 1)) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun hc => covered_succ_iff.mpr ⟨covered_zero, ?_⟩⟩
    exact (covered_succ_iff.mp hc).2
  | succ k ih =>
    obtain ⟨le, eq, _⟩ := step_rx e rx (steppedWith e sig b k)
    rw [← trace_succ, stepped_num] at le eq
    obtain ⟨prev, cov⟩ := ih (fun i hi => same i (Nat.lt_of_lt_of_le hi le))
    have next : traceWith (replaceRx e rx) sig b (k + 1) = traceWith e sig b (k + 1) := by
      rw [trace_succ]
      change resultState (Platform.step _ (raiseSignal (sig k)
        (traceWith (replaceRx e rx) sig b k))) = _
      rw [prev]
      exact eq (same _)
    refine ⟨next, fun hc => covered_succ_iff.mpr ⟨cov (covered_succ_iff.mp hc).1, ?_⟩⟩
    change ¬ UserGap (replaceRx e rx) (raiseSignal (sig (k + 1))
      (traceWith (replaceRx e rx) sig b (k + 1)))
    rw [next]
    exact (covered_succ_iff.mp hc).2

private theorem expose (rx : Frames)
    (same : ∀ i < (traceWith e sig b k).stepNum, rx i = e.rxFrames i)
    (noneAt : rx (traceWith e sig b k).stepNum = none) :
    let z := traceWith (replaceRx e rx) sig b (k + 1)
    postIoNic e (steppedWith e sig b k) =
      if (traceWith e sig b k).stepNum < z.stepNum then some z.nic else none := by
  have eq := (step_rx e rx (steppedWith e sig b k)).2.2
  rw [stepped_num] at eq
  have prev : steppedWith (replaceRx e rx) sig b k = steppedWith e sig b k :=
    congrArg (raiseSignal (sig k)) (before rx same).1
  dsimp only
  rw [trace_succ, prev]
  exact eq noneAt

private structure Aligned (art : KernelArtifact) (w : InitialWorld) (s : GrubBoot.State)
    (b x y : PlatformState) : Prop where
  index : x.stepNum = s.index + y.stepNum
  ticks : x.tsc = y.tsc
  cursor : x.rxCursor = y.rxCursor
  nic : x.nic = y.nic
  events : x.cpu.traceEventsRev = y.cpu.traceEventsRev ++ s.cpu.traceEventsRev
  cpu : x.cpu = { y.cpu with traceEventsRev := x.cpu.traceEventsRev, external := x.cpu.external }
  ram : AgreeOn (DeclaredMemory art w) x.cpu.external y.cpu.external
  outside : AgreeOutside (DeclaredMemory art w) x.cpu.external b.cpu.external

private def Comparisons (art : KernelArtifact) (w : InitialWorld) (s : GrubBoot.State)
    (e : PlatformEnv) (sig : SignalSchedule) (b m : PlatformState) : Prop :=
  ∀ (rx : Frames) (k : Nat),
    let source := replaceRx e rx
    let model := shifted source s
    CoveredPrefix source sig b k →
    MatchedBoundary source b model m sig k ∧
    Aligned art w s b (traceWith source sig b k) (traceWith model sig m k) ∧
    (CoveredPrefix source sig b (k + 1) → obsWith source sig b k = obsWith model sig m k)

private theorem comparisons {dev : BootNic}
    (joins : ∀ rx, GrubBoot.Joins art w (replaceRx e rx) s)
    (boot : bootState art w (shifted e s) = some m)
    (nic : bootNic art.layout w.deviceMac w.nicMmioBase s.cpu.external = some dev)
    (sig : SignalSchedule) :
    Comparisons art w s e (shiftSchedule s.index sig) (actual e s dev) m := by
  intro rx k
  dsimp only
  obtain ⟨_, _, _, _, tail, model, d, suf, _, hm, hd, sim⟩ := joins rx
  unfold GrubBoot.Suffix at suf
  subst tail
  have sameBoot : bootState art w (shifted (replaceRx e rx) s) = some m := boot
  obtain rfl := Option.some.inj (hm.symm.trans sameBoot)
  obtain rfl := Option.some.inj (hd.symm.trans nic)
  intro hc
  obtain ⟨bound, index, ticks, cursor, card, events, cpu, ram, outside, obs⟩ := sim sig k hc
  exact ⟨bound, ⟨index, ticks, cursor, card, events, cpu, ram, outside⟩, fun h => (obs h).1⟩

private theorem postIo_eq (cmp : Comparisons art w s e sig b m)
    (hc : CoveredPrefix e sig b (k + 1)) :
    postIoNic e (steppedWith e sig b k) =
      postIoNic (shifted e s) (steppedWith (shifted e s) sig m k) := by
  let i := (traceWith e sig b k).stepNum
  let j := (traceWith (shifted e s) sig m k).stepNum
  have idx : i = s.index + j := (cmp e.rxFrames k (hc.mono (Nat.le_succ _))).2.1.index
  let rx : Frames := fun p => if p = i then none else e.rxFrames p
  let tailRx : Frames := fun p => rx (s.index + p)
  have keep : ∀ p < i, rx p = e.rxFrames p := fun p hp => ite_eq_right (Nat.ne_of_lt hp)
  have skip : rx i = none := ite_eq_left rfl
  have keep' : ∀ p < j, tailRx p = (shifted e s).rxFrames p :=
    fun p hp => keep (s.index + p) (by omega)
  have skip' : tailRx j = none := by
    change rx (s.index + j) = none
    rw [← idx]
    exact skip
  have left := expose (e := e) (b := b) (sig := sig) (k := k) rx keep skip
  have right := expose (e := shifted e s) (b := m) (sig := sig) (k := k) tailRx keep' skip'
  have covered := (before (e := e) (sig := sig) (b := b) (k := k) rx keep).2 hc
  have after := (cmp rx (k + 1) covered).2.1
  rw [left, right]
  change (if i < (traceWith (replaceRx e rx) sig b (k + 1)).stepNum then
      some (traceWith (replaceRx e rx) sig b (k + 1)).nic else none) =
    if j < (traceWith (shifted (replaceRx e rx) s) sig m (k + 1)).stepNum then
      some (traceWith (shifted (replaceRx e rx) s) sig m (k + 1)).nic else none
  rw [after.index, after.nic, idx]
  simp only [Nat.add_lt_add_iff_left]

private theorem live {accept : ByteArray → Bool} {pa : BitVec 64}
    (cmp : Comparisons art w s e sig b m) (hc : CoveredPrefix e sig b k)
    (h : LiveAcceptedRxByte accept e sig b k pa) :
    LiveAcceptedRxByte accept (shifted e s) sig m k pa := by
  obtain ⟨t, lt, frame, pos, id, v, store, free, mid⟩ := h
  have obs : obsWith e sig b t = obsWith (shifted e s) sig m t :=
    (cmp e.rxFrames t (hc.mono (Nat.le_of_lt lt))).2.2 (hc.mono lt)
  refine ⟨t, lt, ?_, pos, id, v, ?_, ?_, ?_⟩
  · rw [← obs]
    exact frame
  · rw [← obs]
    exact store
  · intro u lo hi
    have card : (traceWith e sig b u).nic = (traceWith (shifted e s) sig m u).nic :=
      (cmp e.rxFrames u (hc.mono hi)).2.1.nic
    rw [← card]
    exact free u lo hi
  · intro j lo hi nic hn
    exact mid j lo hi nic ((postIo_eq cmp (hc.mono hi)).trans hn)

variable {x y u v : PlatformState}

private theorem Aligned.cpl (a : Aligned art w s b x u) : x.cpu.CPL = u.cpu.CPL := by
  rw [a.cpu]

private theorem user_cpu (a : Aligned art w s b x u) (c : Aligned art w s b y v)
    (same : { u.cpu with external := v.cpu.external } = v.cpu) :
    { x.cpu with external := y.cpu.external } = y.cpu := by
  have ev : u.cpu.traceEventsRev = v.cpu.traceEventsRev := by
    rw [← same]
  have tr : x.cpu.traceEventsRev = y.cpu.traceEventsRev := by
    rw [a.events, c.events, ev]
  calc
    _ = { u.cpu with traceEventsRev := x.cpu.traceEventsRev, external := y.cpu.external } :=
      congrArg (fun r : X86.State Ram => { r with external := y.cpu.external }) a.cpu
    _ = { v.cpu with traceEventsRev := y.cpu.traceEventsRev, external := y.cpu.external } := by
      rw [tr]
      exact congrArg (fun r : X86.State Ram =>
        { r with traceEventsRev := y.cpu.traceEventsRev, external := y.cpu.external }) same
    _ = _ := c.cpu.symm

private theorem byte_eq (a : Aligned art w s b x u) (c : Aligned art w s b y v)
    (p : BitVec 64)
    (eq : PhysicalMemory.read u.cpu.external p = PhysicalMemory.read v.cpu.external p) :
    PhysicalMemory.read x.cpu.external p = PhysicalMemory.read y.cpu.external p := by
  by_cases declared : DeclaredMemory art w p
  · exact (a.ram p declared).trans (eq.trans (c.ram p declared).symm)
  · exact (a.outside p declared).trans (c.outside p declared).symm

private theorem transfer (prep : GrubBoot.Preparation art)
    (iso : IngressIsolation art awsInterruptProfile) : PostGrubIngress art := by
  unfold PostGrubIngress
  intro prof w env l h cpu sig rx n₀ n s dev hw he start loader contract run rip nic
  intro accept same env' b rest covered
  let world := GrubBoot.entryWorld w cpu.external s
  have joins (frames : Frames) : GrubBoot.Joins art world (replaceRx env frames) s := by
    have valid : l.Valid w (replaceRx env frames) cpu.external :=
      ⟨loader.mbiHeader, loader.memoryMap, loader.commandLine, loader.modules, loader.spanLayout⟩
    obtain ⟨z, reached, _, _, _, entry, _⟩ :=
      (prep.2.2 w (replaceRx env frames) l h cpu hw he start valid contract).1 sig n₀
    have arrive := (run_rx env frames h sig { cpu } n₀).trans run
    have eq : z = s := Option.some.inj (reached.symm.trans arrive)
    subst z
    exact (entry rip).2.2
  obtain ⟨valid, _, _, _, tail, m, _, suf, tailValid, boot, _, _⟩ := joins env.rxFrames
  unfold GrubBoot.Suffix at suf
  subst tail
  have initial : Booted art world (shifted env s) m := ⟨valid, tailValid, boot⟩
  have cmp : Comparisons art world s env rest b m :=
    comparisons (dev := dev) joins initial.2.2 nic sig
  have left := (cmp env.rxFrames n covered).1
  obtain ⟨paired, states⟩ := iso world (shifted env s) rest (fun i => rx (s.index + i))
    n m initial same left.1
  have right (i : Nat) (hc : CoveredPrefix env' rest b i) :
      MatchedBoundary env' b (shifted env' s) m rest i := (cmp rx i hc).1
  have cov' := (matched_coverage_iff right n).mpr paired.1
  refine ⟨(run_rx env rx h sig { cpu } n₀).trans run,
    ⟨cov', left.2.trans (paired.2.trans (right n cov').2.symm)⟩, ?_⟩
  intro k hk
  obtain ⟨slots, cpl, ticks, card, steps, cursor, user, ram, accepted, outputs⟩ := states k hk
  obtain ⟨a, ao⟩ := (cmp env.rxFrames k (covered.mono hk)).2
  obtain ⟨c, co⟩ := (cmp rx k (cov'.mono hk)).2
  refine ⟨fun i p hp => byte_eq a c p (slots i p hp), a.cpl.trans (cpl.trans c.cpl.symm),
    a.ticks.trans (ticks.trans c.ticks.symm),
    (congrArg ingressNic a.nic).trans (card.trans (congrArg ingressNic c.nic).symm),
    a.index.trans ((congrArg (s.index + ·) steps).trans c.index.symm),
    a.cursor.trans (cursor.trans c.cursor.symm), ?_,
    fun p hp => byte_eq a c p (ram p hp),
    fun p hp => byte_eq a c p (accepted p (live cmp (covered.mono hk) hp)), ?_⟩
  · intro userMode
    exact user_cpu a c (user (userMode.imp (a.cpl.symm.trans ·) (c.cpl.symm.trans ·)))
  · intro lt
    have lobs : obsWith env rest b k = obsWith (shifted env s) rest m k :=
      ao (covered.mono lt)
    have robs : obsWith env' rest b k = obsWith (shifted env' s) rest m k :=
      co (cov'.mono lt)
    rw [lobs, robs]
    exact outputs lt

end PostGrub

variable [Kernel.Proofs.NetworkConfig]

theorem postGrubIngress (boot : selectedBootPreparation)
    (isolation : selectedIngressIsolation) : selectedPostGrubIngress :=
  PostGrub.transfer (art := Kernel.Proofs.selectedKernel) boot.2 isolation

end Kernel.Proofs.Direct
