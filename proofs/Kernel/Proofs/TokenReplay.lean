import Kernel.Spec.CoveredRun.Run
import Kernel.Proofs.ProcessBoundary

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option backward.isDefEq.lazyWhnfCore true

namespace Kernel.Proofs.CoveredRun

open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Proofs Kernel.Proofs.Direct
open Kernel.Proofs.Checked.Execution

namespace TokenReplay

/- The checked transition compares RAM after DMA. To transfer the device guards
   to a perturbed CPU result, pause successive parts of the device at this tick.
   All these choices give the same CPU result and the same preceding trace. -/
section Device
open Kernel.Proofs.Checked.Ena
open scoped Kernel.Proofs.Direct.Service
openEnaInternals

variable {cfg : Ena.Config} {d : Ena.Device} {m n : Ram} {i : Ena.Input}
  {a : Checked.Ena.Step cfg m} {b : Checked.Ena.Step cfg n}

private def Equivalent (cfg : Ena.Config) (d : Ena.Device) (m n : Ram) : Prop :=
  barEvents cfg m = barEvents cfg n ∧
    ∀ i : Ena.Input, (applyBar0Writes cfg d m i).nic = (applyBar0Writes cfg d n i).nic ∧
      Service.Memory cfg (applyBar0Writes cfg d m i).ram (applyBar0Writes cfg d n i).ram

private def repaired (s : Checked.Ena.Step cfg m) :=
  [Reg.ver, Reg.ctrlVer, Reg.caps, Reg.devSts, Reg.acqTail].foldl Service.Shadow.repair s

private def untouched (p : Addr) : Prop :=
  p.toNat < 0xa8000000 ∨ Window 0xa8000010 28 p ∨ Window 0xa8000034 12 p ∨
    Window 0xa8000060 8 p

private theorem repair_frame (s : Checked.Ena.Step cfg m) :
    Frame untouched s.ram (repaired s).ram := by
  unfold repaired
  apply List.foldlRecOn (motive := fun t : Checked.Ena.Step cfg m =>
    Frame untouched s.ram t.ram) _ _ (.refl _)
  intro t prev off mem
  refine prev.trans ?_
  unfold Service.Shadow.repair
  split
  · exact .refl _
  have small : off + 4 ≤ barSize := by
    have all : ∀ j ∈ [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail],
        j + 4 ≤ barSize := by decide
    exact all off mem
  rw [(Service.Shadow.write t small _).2,Service.bar_base]
  change Frame untouched _ (put _ (0xa8000000+off) 4 _)
  change off + 4 ≤ 8192 at small
  apply Frame.block _ _ _ _ (by omega)
  intro p hp
  unfold untouched Window at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false,Reg.ver,Reg.ctrlVer,Reg.caps,
    Reg.devSts,Reg.acqTail] at mem
  omega

private structure Compared (a : Checked.Ena.Step cfg m) (b : Checked.Ena.Step cfg n) : Prop where
  nic : a.nic = b.nic
  mem : Service.Memory cfg (repaired a).ram (repaired b).ram

private theorem Compared.reg (h : Compared a b) {off len : Nat}
    (fit : (0x10 ≤ off ∧ off + len ≤ 0x2c) ∨ (0x34 ≤ off ∧ off + len ≤ 0x40) ∨
      (0x60 ≤ off ∧ off + len ≤ 0x68)) :
    regWord cfg a.ram off len = regWord cfg b.ram off len := by
  unfold regWord
  have same : readBytes a.ram (cfg.mmioBase.toNat + off) len =
      readBytes b.ram (cfg.mmioBase.toNat + off) len := by
    apply Service.read_agree
    intro j lt
    have hp : untouched (BitVec.ofNat 64 (cfg.mmioBase.toNat + off + j)) := by
      rw [Service.bar_base]
      change untouched (BitVec.ofNat 64 (0xa8000000 + off + j))
      unfold untouched Window
      rw [addr_nat (by omega)]
      omega
    refine ((repair_frame a) _ hp).symm.trans (Eq.trans (h.mem _ ?_) ((repair_frame b) _ hp))
    rw [Nat.add_assoc]
    exact .inr (Service.bar_inside cfg (by change off+j < 8192; omega))
  rw [same]

private theorem Compared.wire (h : Compared a b) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (safe : DmaRun.SafeAdmin b.nic b.ram) : DmaRun.SafeAdmin a.nic a.ram := by
  rw [h.nic]
  intro tail hit
  obtain ⟨count,cmd,read,ok⟩ := safe tail hit
  refine ⟨count,cmd,Eq.trans ?_ read,ok⟩
  apply Service.read_agree
  intro j lt
  let p := BitVec.ofNat 64 (ringEntry enaAqBase 32 64 b.nic.adminHead + j)
  have inside : (0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000) := by
    change 0x1600000 ≤ (BitVec.ofNat 64 (0x1601000 + b.nic.adminHead % 32 * 64 + j)).toNat ∧
      (BitVec.ofNat 64 (0x1601000 + b.nic.adminHead % 32 * 64 + j)).toNat < 0x1a00000
    rw [addr_nat (by omega)]
    omega
  have hp : untouched p := .inl (by omega)
  have wr : cfg.writable p := .inl (by rw [dma]; exact inside)
  exact ((repair_frame a) p hp).symm.trans ((h.mem _ wr).trans (repair_frame b p hp))

private theorem control_input (s : Checked.Ena.Step cfg m) (i : Ena.Input)
    (fetch ready rx : Bool) (writes : List Ena.RxWrite) :
    serviceControl s
      { i with txFetchReady := fetch, txReady := ready, rxReady := rx, rxWrites := writes } =
        serviceControl s i := by
  simp only [NicBar.control_split]
  rfl

private theorem prepare_input (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input)
    (fetch ready : Bool) (writes : List Ena.RxWrite) :
    prepareService cfg d m { i with txFetchReady := fetch, txReady := ready, rxWrites := writes }
      (barEvents cfg m) = prepareService cfg d m i (barEvents cfg m) := by
  let a := DmaRun.captureStep cfg d m
  let j := { i with txFetchReady := fetch, txReady := ready, rxWrites := writes }
  change repaired (finishRx (serviceControl a j) j) = repaired (finishRx (serviceControl a i) i)
  have eq : serviceControl a j = serviceControl a i :=
    control_input a i fetch ready i.rxReady writes
  have same (s : Checked.Ena.Step cfg m) : finishRx s j = finishRx s i := rfl
  rw [eq,same]

private theorem no_async (cfg : Ena.Config) (d : Ena.Device) (m : Ram) (i : Ena.Input) :
    applyBar0Writes cfg d m { i with rxWrites := [] } = applyBar0Writes cfg d m i := by
  have front : prepareService cfg d m { i with rxWrites := [] } (barEvents cfg m) =
      prepareService cfg d m i (barEvents cfg m) :=
    prepare_input cfg d m i i.txFetchReady i.txReady []
  have same (s : Checked.Ena.Step cfg m) : serviceTx s { i with rxWrites := [] } = serviceTx s i := rfl
  dsimp only [applyBar0Writes]
  rw [front,same]

private theorem tx_stopped (s : Checked.Ena.Step cfg m) (i : Ena.Input) :
    serviceTx s { i with txReady := false, txFetchReady := false } = s := by
  have done : completeTx s false = s := by
    dsimp only [completeTx]
    cases s.nic.ctrl.txPending <;> rfl
  unfold serviceTx
  cases s.nic.ctrl.txTail <;> exact done

private theorem prepared (eq : Equivalent cfg d m n) (i : Ena.Input) :
    let a := prepareService cfg d m i (barEvents cfg m)
    let b := prepareService cfg d n i (barEvents cfg n)
    a.nic = b.nic ∧ Service.Memory cfg a.ram b.ram := by
  let stop := { i with txReady := false, txFetchReady := false }
  obtain ⟨nic,ram⟩ := eq.2 stop
  dsimp only [applyBar0Writes,stop] at nic ram
  rw [tx_stopped _ i,tx_stopped _ i] at nic ram
  have first (r : Ram) : prepareService cfg d r stop (barEvents cfg r) =
      prepareService cfg d r i (barEvents cfg r) :=
    prepare_input cfg d r i false false i.rxWrites
  rw [first m,first n] at nic ram
  exact ⟨nic,ram⟩

private theorem rx_stopped (s : Checked.Ena.Step cfg m) (i : Ena.Input) :
    finishRx s { i with rxReady := false } = s := by
  unfold finishRx
  cases s.nic.ctrl.pendingRx <;> cases s.nic.rx <;> rfl

private theorem controlled (eq : Equivalent cfg d m n) (i : Ena.Input) :
    Compared (serviceControl (DmaRun.captureStep cfg d m) i)
      (serviceControl (DmaRun.captureStep cfg d n) i) := by
  obtain ⟨nic,ram⟩ := prepared eq { i with rxReady := false }
  dsimp only [prepareService] at nic ram
  rw [rx_stopped _ i,rx_stopped _ i] at nic ram
  have front {r : Ram} (s : Checked.Ena.Step cfg r) :
      serviceControl s { i with rxReady := false } = serviceControl s i :=
    control_input s i i.txFetchReady i.txReady false i.rxWrites
  rw [front,front] at nic ram
  have same {r : Ram} (s : Checked.Ena.Step cfg r) : (repaired s).nic = s.nic :=
    (DmaRun.repaired s [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  refine ⟨?_,ram⟩
  exact (same _).symm.trans (nic.trans (same _))

private theorem event_stopped (s : Checked.Ena.Step cfg m) (i : Ena.Input) :
    serviceControl s { i with event := none, eventReady := false } =
      NicBar.adminPhase (NicBar.readPhase s i) i := by
  rw [NicBar.control_split]
  let t := NicBar.adminPhase (NicBar.readPhase s i) i
  change NicBar.sendEvent t { i with event := none, eventReady := false } = t
  dsimp only [NicBar.sendEvent]
  cases t.nic.ctrl.pendingEvents <;> rfl

private theorem administered (eq : Equivalent cfg d m n) (i : Ena.Input) :
    Compared (NicBar.adminPhase (NicBar.readPhase (DmaRun.captureStep cfg d m) i) i)
      (NicBar.adminPhase (NicBar.readPhase (DmaRun.captureStep cfg d n) i) i) := by
  have seen := controlled eq { i with event := none, eventReady := false }
  rw [event_stopped _ i,event_stopped _ i] at seen
  exact seen

private theorem admin_stopped (s : Checked.Ena.Step cfg m) (i : Ena.Input) :
    NicBar.adminPhase s { i with adminReady := false } = s := by
  unfold NicBar.adminPhase
  cases s.nic.ctrl.adminTail <;> rfl

private theorem read (eq : Equivalent cfg d m n) (i : Ena.Input) :
    Compared (NicBar.readPhase (DmaRun.captureStep cfg d m) i)
      (NicBar.readPhase (DmaRun.captureStep cfg d n) i) := by
  have seen := administered eq { i with adminReady := false }
  rw [admin_stopped _ i,admin_stopped _ i] at seen
  exact seen

private theorem read_stopped (s : Checked.Ena.Step cfg m) :
    NicBar.readPhase s { readReady := false } = s := by
  unfold NicBar.readPhase
  cases s.nic.ctrl.readRequest <;> rfl

private theorem captured (eq : Equivalent cfg d m n) :
    Compared (DmaRun.captureStep cfg d m) (DmaRun.captureStep cfg d n) := by
  have seen := read eq { readReady := false }
  rw [read_stopped,read_stopped] at seen
  exact seen

private theorem targets (eq : Equivalent cfg d m n)
    (h : DmaRun.ControlTargets (DmaRun.captureStep cfg d n) i) :
    DmaRun.ControlTargets (DmaRun.captureStep cfg d m) i := by
  have a := captured eq
  have b := read eq i
  have c := administered eq i
  constructor
  · unfold DmaRun.ReadTarget
    rw [a.nic,a.reg (off := Reg.mmioResp) (len := 8) (by decide)]
    exact h.read
  · unfold DmaRun.AcqTarget
    rw [b.nic,b.reg (off := Reg.acqBase) (len := 8) (by decide),
      b.reg (off := Reg.acqCaps) (len := 4) (by decide)]
    exact h.admin
  · rcases h.event with regs | empty
    · left
      constructor
      · rw [c.reg (by decide)]
        exact regs.base
      · rw [c.reg (by decide)]
        exact regs.caps
    · right
      rw [c.nic]
      exact empty

private theorem tx (eq : Service.Memory cfg m n) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (h : EgressRun.ReadsTx cfg d n) : EgressRun.ReadsTx cfg d m := by
  refine ⟨by rw [eq.owedTx]; exact h.valid,?_⟩
  intro p id f debt
  rw [eq.owedTx] at debt
  obtain ⟨posted,small,size⟩ := h.sources _ _ _ debt
  obtain ⟨desc,read,addr⟩ := posted.descriptor
  refine ⟨⟨posted.queue,desc,?_,addr⟩,small,size⟩
  refine (eq.dma ?_).trans read
  apply Service.Replay.insideDma dma
  · change 0x1600000 ≤ 0x1604000 + 16 * (p % 256)
    omega
  · change 0x1604000 + 16 * (p % 256) + 16 ≤ 0x1a00000
    omega

private theorem guards (eq : Equivalent cfg d m n) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (h : DmaRun.Guards cfg d n i) : DmaRun.Guards cfg d m i := by
  have a := captured eq
  have b := prepared eq i
  have pending : DmaRun.RxCqTarget (serviceControl (DmaRun.captureStep cfg d m) i).nic := by
    rw [(controlled eq i).nic]
    exact h.prepare.rx
  refine ⟨⟨targets eq h.prepare.control,pending⟩,?_,⟨?_,?_,pending,?_,?_⟩,?_⟩
  · rw [b.1]
    exact h.tx
  · rw [eq.1]
    exact h.inputs.sq
  · intro s tail ready
    dsimp only [s] at tail ⊢
    rw [a.nic] at tail
    unfold RunIngress.AqLayout
    rw [a.reg (off := Reg.aqBase) (len := 8) (by decide),
      a.reg (off := Reg.aqCaps) (len := 4) (by decide)]
    exact h.inputs.aq tail ready
  · intro s ready
    dsimp only [s]
    rw [b.1]
    exact tx b.2 dma (h.inputs.tx ready)
  · rw [(eq.2 i).1]
    exact h.inputs.targets
  · intro s ready
    exact a.wire dma (h.admin ready)

end Device

section Replay

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k : Nat} {t u : BusCpu}

private def probe (e : PlatformEnv) (k : Nat) (i : Ena.Input) : PlatformEnv :=
  { e with
    nicInput := fun j => if j = k then { i with rxWrites := [] } else e.nicInput j
    rxFrames := fun j => if j = k then none else e.rxFrames j }

private theorem unchanged (e : PlatformEnv) (i : Ena.Input) (lt : x.stepNum < k) (t : BusCpu) :
    complete (probe e k i) x t = complete e x t := by
  simp only [complete,Checked.Platform.deviceJournal,tscAfter,probe,ite_eq_right (Nat.ne_of_lt lt)]

private theorem probePrefix {P : Check} (path : Span e sig P 0 b k x) (init : b.stepNum = 0)
    (i : Ena.Input) :
    x.stepNum = k ∧ CoveredPrefix (probe e k i) sig b k ∧ traceWith (probe e k i) sig b k = x := by
  have result := path.fold (fun j a => a.stepNum = j ∧
    (j ≤ k → CoveredPrefix (probe e k i) sig b j ∧ traceWith (probe e k i) sig b j = a))
    ⟨init,fun _ => ⟨covered_zero,rfl⟩⟩ (by
      intro j a c o prev edge _
      refine ⟨edge.timing.1.trans (congrArg Nat.succ prev.1),?_⟩
      intro le
      obtain ⟨cov,atA⟩ := prev.2 (Nat.le_of_lt le)
      have bound : (raiseSignal (sig j) a).stepNum < k := by
        rw [(raised_fields (sig j) a).2.2.1,prev.1]
        exact le
      obtain ⟨v,hv,rfl,rfl⟩ := retired_iff.mp edge
      have alt : BusStep (probe e k i) (raiseSignal (sig j) a) v := hv
      obtain ⟨next,atC,_⟩ := Edge.actual (sig := sig) (k := j) alt.retire atA cov
      rw [unchanged e i bound] at atC
      exact ⟨next,atC⟩)
  exact ⟨result.1,result.2 (Nat.le_refl _)⟩

private theorem probe_result (e : PlatformEnv) (i : Ena.Input) (t : BusCpu) (index : x.stepNum = k) :
    let io := Checked.Ena.applyBar0Writes x.nic.cfg x.nic.dev t.external.ram i
    (complete (probe e k i) x t).1.nic.dev = io.nic ∧
      (complete (probe e k i) x t).1.cpu.external = io.ram := by
  have ni : (probe e k i).nicInput x.stepNum = { i with rxWrites := [] } := by simp only [probe,ite_eq_left index]
  have rx : (probe e k i).rxFrames x.stepNum = none := by simp only [probe,ite_eq_left index]
  dsimp only [complete,NicState.checkedAfterInstruction,NicState.checkedDeliverAsyncRx]
  rw [ni,rx]
  dsimp only [Checked.Ena.deliverAsyncRx]
  rw [no_async]
  exact ⟨rfl,rfl⟩

private theorem observe (hw : valid w) (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : x.nic.cfg.mmioBase = w.nicMmioBase)
    (nic : x.nic = y.nic) (index : x.stepNum = k) (index' : y.stepNum = k)
    (same : ∀ i, StatesAgreeOutside (w.inPayload 3)
      (complete (probe e k i) x t).1 (complete (probe e k i) y u).1)
    (log : (complete (probe e k {}) x t).2 = (complete (probe e k {}) y u).2) :
    Equivalent x.nic.cfg x.nic.dev u.external.ram t.external.ram := by
  constructor
  · have ev := congrArg StepObs.mmioWrites log.symm
    change Ena.barEvents y.nic.cfg u.external.ram = Ena.barEvents x.nic.cfg t.external.ram at ev
    rwa [← nic] at ev
  intro i
  have dev := congrArg NicState.dev (same i).1.symm
  have ram := Service.memory_of_agree dma bar (m := (complete (probe e k i) y u).1.cpu.external)
    (n := (complete (probe e k i) x t).1.cpu.external)
    (fun p hp => ((same i).2.2.2.2.2 p (fun key => key_disjoint hw p key hp)).symm)
  rw [(probe_result e i u index').1,(probe_result e i t index).1,← nic] at dev
  rw [(probe_result e i u index').2,(probe_result e i t index).2,← nic] at ram
  exact ⟨dev,ram⟩

variable [NetworkConfig]

private theorem boot (hb : Booted pin w e b) (i : Ena.Input) :
    Booted pin w (probe e k i) b := by
  refine ⟨hb.1,hb.2.1,?_⟩
  have h := hb.2.2
  rw [boot_unfold,entry_decompose] at h ⊢
  exact h

private theorem varying {I : Invariant} (rules : RunRules I) (hb : Booted pin w e b)
    (path : Span e sig (RunEdge w e sig) 0 b k x)
    (same : StatesAgreeOutside (w.inPayload 3) (raiseSignal (sig k) x) y)
    (back : SameBacking (raiseSignal (sig k) x).cpu.external y.cpu.external)
    (away : (raiseSignal (sig k) x).cpu.CPL ≠ 0 ∨
      (raiseSignal (sig k) x).cpu.CR3 ≠ c6iMetalLayout.slotPml4 0)
    (left : BusStep e (raiseSignal (sig k) x) t) (right : BusStep e y u) (i : Ena.Input) :
    let a := complete (probe e k i) (raiseSignal (sig k) x) t
    let c := complete (probe e k i) y u
    StatesAgreeOutside (w.inPayload 3) a.1 c.1 ∧ a.2 = c.2 := by
  obtain ⟨_,cov,atX⟩ := probePrefix path (entry hb).step i
  have l : BusStep (probe e k i) (raiseSignal (sig k) x) t := left
  have r : BusStep (probe e k i) y u := right
  have checked := rules.checked (boot hb i) cov atX l.retire
  obtain ⟨z,step,post⟩ := checked.replay y same back away
  obtain ⟨rfl,obs⟩ := PlatformStepResult.next.inj (step.symm.trans r.retire)
  exact ⟨post,obs⟩

private theorem checked {I : Invariant} (rules : RunRules I) (hb : Booted pin w e b)
    (cov : CoveredPrefix e sig b (k+1))
    (same : StatesAgreeOutside (w.inPayload 3) (steppedWith e sig b k) y)
    (back : SameBacking (steppedWith e sig b k).cpu.external y.cpu.external)
    (away : (steppedWith e sig b k).cpu.CPL ≠ 0 ∨
      (steppedWith e sig b k).cpu.CR3 ≠ c6iMetalLayout.slotPml4 0) :
    ∃ z, Kernel.Spec.Platform.step e y = .next z (obsWith e sig b k) ∧
      StatesAgreeOutside (w.inPayload 3) (traceWith e sig b (k+1)) z := by
  have pre := cov.mono (Nat.le_succ k)
  have here := RunSecurity.atTrace rules.run hb pre
  obtain ⟨v,left,_⟩ := here.retirement rules.run cov
  have edge := next_actual (e := e) (sig := sig) (b₀ := b) (k := k) ⟨_,_,left.retire⟩
  obtain ⟨z,step,post⟩ := (rules.checked hb pre rfl edge).replay y same back away
  obtain ⟨r,right,_,_⟩ := retired_iff.mp step
  have paired := varying rules hb here.inv.1 same back away left right
  have index : (steppedWith e sig b k).stepNum = k :=
    (raised_fields (sig k) _).2.2.1.trans here.index
  obtain ⟨dma,bar⟩ := DmaRun.config hb sig k
  have eq := observe (e := e) (t := v) (u := r) hb.1 dma bar same.1 index
    (same.2.1.symm.trans index) (fun i => (paired i).1) (paired {}).2
  have guard := guards eq dma (ProcessBoundary.family.guards hb cov left)
  have actual := Service.Replay.atInput guard dma (e.rxFrames (steppedWith e sig b k).stepNum)
  rw [same.1,same.2.1] at actual
  exact ⟨z,(DmaRun.Replay.step_eq (x := y) actual right.ram).trans step,post⟩

end Replay
end TokenReplay

open Kernel.Spec.CoveredRun Kernel.Spec.Guarantees.Definitions

/-- Replay each covered step except those taken at ring zero with the service
page tables. The observation includes the device journal even on NMI delivery. -/
theorem tokenFileIsolated {d : Destination} {r : Run (configured d)} {t : Nat}
    (cov : r.Covered t) : TokenFileIsolated r t := by
  letI : NetworkConfig := ⟨d⟩
  have hb : Booted pin r.world r.env r.initial := r.boot
  have sim : Refinement.Match r.env r.signals r.initial := ProcessBoundary.replay hb
  intro k lt
  have pre : r.Covered (k + 1) := cov.mono lt
  dsimp only [Run.obs, Run.state]
  rw [sim.stepped (pre.mono (Nat.le_succ k)), sim.obs pre, sim.state pre]
  intro away m back same
  apply TokenReplay.checked ProcessBoundary.family.rest.costed.remaining.driver.rules hb
    (sim.covered.mp pre) _ _ away
  · exact ⟨rfl,rfl,rfl,rfl,rfl,fun p h => (same p h).symm⟩
  · exact fun p => (back p).symm

end Kernel.Proofs.CoveredRun
