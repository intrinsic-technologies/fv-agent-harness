import Kernel.Proofs.ServiceControl

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m} {t : Kernel.Proofs.Checked.Ena.Step cfg n}

openEnaInternals

theorem Pair.journal (h : Pair s t) : s.journal = t.journal :=
  congrArg List.reverse h.log

theorem Pair.writable (h : Pair s t) (w : DmaWrite) (hw : w ∈ s.journal) :
    cfg.deviceWritable w.addr :=
  h.support w (List.mem_reverse.mp hw)

theorem journal (d : Ena.Device) (frame : Option ByteArray) (i : Ena.Input) (h : Memory cfg m n) :
    Kernel.Proofs.Checked.Ena.deviceJournal cfg d m frame i = Kernel.Proofs.Checked.Ena.deviceJournal cfg d n frame i := by
  have io := operation d i h
  have rx := asynchronous (applyBar0Writes cfg d n i).nic frame i io.mem
  unfold Kernel.Proofs.Checked.Ena.deviceJournal
  dsimp only
  rw [io.journal,io.nic,rx.journal]

theorem journal_support (cfg : Ena.Config) (d : Ena.Device) (m : Ram)
    (frame : Option ByteArray) (i : Ena.Input) :
    ∀ w ∈ Kernel.Proofs.Checked.Ena.deviceJournal cfg d m frame i, cfg.deviceWritable w.addr := by
  have io := operation d i (cfg := cfg) (m := m) (n := m) (fun _ _ => rfl)
  have rx := asynchronous (applyBar0Writes cfg d m i).nic frame i io.mem
  intro w hw
  rcases List.mem_append.mp hw with ho | hr
  · exact io.writable w ho
  · exact rx.writable w hr

structure Matched (cfg : Ena.Config) (x y : PlatformState × StepObs) : Prop where
  nic : x.1.nic = y.1.nic
  step : x.1.stepNum = y.1.stepNum
  cursor : x.1.rxCursor = y.1.rxCursor
  mmio : x.2.mmioWrites = y.2.mmioWrites
  tx : x.2.txFrames = y.2.txFrames
  rx : x.2.rxFrames = y.2.rxFrames
  log : x.2.deviceJournal = y.2.deviceJournal
  memory : Memory cfg x.1.cpu.external y.1.cpu.external

variable {b c : PlatformState} {e f : PlatformEnv} {u v : BusCpu} {w : InitialWorld}

theorem simulate_with (nic : b.nic = c.nic) (step : b.stepNum = c.stepNum)
    (cur : b.rxCursor = c.rxCursor) (i : e.nicInput b.stepNum = f.nicInput c.stepNum)
    (frame : e.rxFrames b.stepNum = f.rxFrames c.stepNum)
    (ram : Memory b.nic.cfg u.external.ram v.external.ram) :
    Matched b.nic.cfg (complete e b u) (complete f c v) := by
  have io := operation b.nic.dev (e.nicInput b.stepNum) ram
  let z := applyBar0Writes b.nic.cfg b.nic.dev v.external.ram (e.nicInput b.stepNum)
  have rx := asynchronous z.nic (e.rxFrames b.stepNum) (e.nicInput b.stepNum) io.mem
  constructor <;>
    simp only [complete,Kernel.Proofs.Checked.Platform.deviceJournal,← nic,← i,← frame]
  all_goals try dsimp only [NicState.checkedAfterInstruction,NicState.checkedDeliverAsyncRx]
  · rw [io.nic]
    exact congrArg (NicState.mk b.nic.cfg) rx.nic
  · rw [step]
  · rw [io.nic,rx.rx,cur]
  · exact io.mmio
  · exact io.tx
  · rw [io.nic]
    exact rx.rx
  · exact journal _ _ _ ram
  · rw [io.nic]
    exact rx.mem

theorem simulate (e : PlatformEnv) (nic : b.nic = c.nic)
    (step : b.stepNum = c.stepNum) (cur : b.rxCursor = c.rxCursor)
    (ram : Memory b.nic.cfg u.external.ram v.external.ram) :
    Matched b.nic.cfg (complete e b u) (complete e c v) :=
  simulate_with nic step cur (congrArg _ step) (congrArg _ step) ram

theorem memory_of_agree (dma : cfg.dma = c6iMetalLayout.nicDma) (bar : cfg.mmioBase = w.nicMmioBase)
    (h : AgreeOn (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m n) : Memory cfg m n := by
  intro p hp
  unfold Ena.Config.writable Ena.Config.bar0Range at hp
  rw [dma,bar] at hp
  exact h p hp

theorem supported (e : PlatformEnv) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : b.nic.cfg.mmioBase = w.nicMmioBase) (d : DmaWrite) (hd : d ∈ Kernel.Proofs.Checked.Platform.scheduledWrites e b) :
    NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w d.addr := by
  have h : b.nic.cfg.writable d.addr := journal_support b.nic.cfg b.nic.dev b.cpu.external
    (e.rxFrames b.stepNum) (e.nicInput b.stepNum) d hd
  unfold Ena.Config.writable Ena.Config.bar0Range at h
  rw [dma,bar] at h
  exact h

variable {P : Addr → Prop}

theorem replay_agree (ws : List DmaWrite) (h : AgreeOn P m n) :
    AgreeOn P (Ena.replayWrites m ws) (Ena.replayWrites n ws) := by
  induction ws generalizing m n with
  | nil => exact h
  | cons x xs ih =>
    apply ih
    intro p hp
    change peek (PhysicalMemory.write m x.addr x.value) p =
      peek (PhysicalMemory.write n x.addr x.value) p
    rw [peek_write,peek_write,show peek m p = peek n p from h _ hp]

theorem ram_agree (log : (complete e b u).2.deviceJournal = (complete f c v).2.deviceJournal)
    (ram : AgreeOn P u.external.ram v.external.ram) :
    AgreeOn P (complete e b u).1.cpu.external (complete f c v).1.cpu.external := by
  have left : (complete e b u).1.cpu.external =
      Ena.replayWrites u.external.ram (complete e b u).2.deviceJournal :=
    (ena_replay b.nic.cfg b.nic.dev u.external.ram (e.rxFrames b.stepNum) (e.nicInput b.stepNum)).symm
  have right : (complete f c v).1.cpu.external =
      Ena.replayWrites v.external.ram (complete f c v).2.deviceJournal :=
    (ena_replay c.nic.cfg c.nic.dev v.external.ram (f.rxFrames c.stepNum) (f.nicInput c.stepNum)).symm
  rw [left,right,log]
  exact replay_agree _ ram

private theorem obs_eq {x y : StepObs}
    (uart : x.uartWrites = y.uartWrites)
    (reads : x.portReads = y.portReads) (writes : x.portWrites = y.portWrites)
    (mmio : x.mmioWrites = y.mmioWrites) (tx : x.txFrames = y.txFrames)
    (rx : x.rxFrames = y.rxFrames) (log : x.deviceJournal = y.deviceJournal) :
    x = y := by
  cases x
  cases y
  rw [StepObs.mk.injEq]
  exact ⟨uart,reads,writes,mmio,tx,rx,log⟩

theorem paired (e : PlatformEnv) (before : StatesAgreeOutside P b c)
    (cpu : {u with external := v.external} = v)
    (uart : u.external.writesRev = v.external.writesRev)
    (ram : AgreeOutside P u.external.ram v.external.ram)
    (sep : ∀ p, P p → ¬ b.nic.cfg.writable p) :
    (complete e b u).2 = (complete e c v).2 ∧
    StatesAgreeOutside P (complete e b u).1 (complete e c v).1 := by
  obtain ⟨nic,step,tsc,cur,regs,_⟩ := before
  have device := simulate (u := u) (v := v) e nic step cur
    (fun p hp => ram p (fun hidden => sep p hidden hp))
  refine ⟨?_,device.nic,device.step,?_,device.cursor,?_,ram_agree (P := fun p => ¬ P p) device.log ram⟩
  · have prev : b.cpu.traceEventsRev.length = c.cpu.traceEventsRev.length := by
      have eq := congrArg (fun x : X86.State Ram => x.traceEventsRev.length) regs
      exact eq
    have trace : u.traceEventsRev = v.traceEventsRev := by
      have eq := congrArg X86.State.traceEventsRev cpu
      exact eq
    apply obs_eq (congrArg List.reverse uart) _ _ device.mmio device.tx device.rx device.log
    · change extractNewPortReads b.cpu.traceEventsRev.length u.traceEventsRev =
          extractNewPortReads c.cpu.traceEventsRev.length v.traceEventsRev
      rw [prev,trace]
    · change extractNewPortWrites b.cpu.traceEventsRev.length u.traceEventsRev =
          extractNewPortWrites c.cpu.traceEventsRev.length v.traceEventsRev
      rw [prev,trace]
  · change tscAfter e b 1 = tscAfter e c 1
    rw [tscAfter,tscAfter,tsc,step]
  · exact congrArg (fun x : BusCpu => {x with external := (complete e c v).1.cpu.external}) cpu

theorem paired_key (hw : valid w) (e : PlatformEnv)
    (before : StatesAgreeOutside (w.inPayload 3) b c)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (cpu : {u with external := v.external} = v)
    (uart : u.external.writesRev = v.external.writesRev)
    (ram : AgreeOutside (w.inPayload 3) u.external.ram v.external.ram) :
    (complete e b u).2 = (complete e c v).2 ∧
    StatesAgreeOutside (w.inPayload 3) (complete e b u).1 (complete e c v).1 := by
  apply paired e before cpu uart ram
  intro p hp hn
  unfold Ena.Config.writable Ena.Config.bar0Range at hn
  rw [dma,bar] at hn
  exact key_disjoint hw _ hp hn

end Kernel.Proofs.Direct.Service
