import Kernel.Proofs.ServiceBytes
import Kernel.Proofs.ServiceInit

namespace Kernel.Proofs.Direct.Service
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {cfg : Ena.Config} {m : Ram}

openEnaInternals

def pollWords := triggers ++ [Reg.ver, Reg.ctrlVer, Reg.caps, Reg.devSts, Reg.acqTail]

def PollByte (cfg : Ena.Config) (p : Addr) : Prop :=
  ∃ off ∈ pollWords, ∃ i < 4, p = BitVec.ofNat 64 (cfg.mmioBase.toNat + off + i)

theorem poll_bar (cfg : Ena.Config) (p : Addr) (hp : PollByte cfg p) :
    cfg.bar0Range.contains p := by
  obtain ⟨off,ho,i,hi,rfl⟩ := hp
  rw [Nat.add_assoc]
  apply bar_inside
  have bounds := (show ∀ k ∈ pollWords, k + 4 ≤ barSize by decide) off ho
  omega

structure Armed (cfg : Ena.Config) (m : Ram) : Prop where
  events : barEvents cfg m = []
  current :
    let s := beginStep cfg {} m
    regCurrent s Reg.caps = true ∧ regCurrent s Reg.devSts = true ∧
    regCurrent s Reg.acqTail = true
  versions :
    let s := beginStep cfg {} m
    regCurrent s Reg.ver = true ∧ regCurrent s Reg.ctrlVer = true

theorem Bar.armed (h : Bar cfg m resetByte) : Armed cfg m :=
  ⟨no_events h,registers h,versions h⟩

theorem Armed.frame {n : Ram} (h : Armed cfg m) (cpu : Frame (PollByte cfg) m n) : Armed cfg n := by
  have read (off : Nat) (ho : off ∈ pollWords) :
      readBytes n (cfg.mmioBase.toNat + off) 4 = readBytes m (cfg.mmioBase.toNat + off) 4 :=
    read_agree (fun i hi => cpu _ ⟨off,ho,i,hi,rfl⟩)
  have cur (off : Nat) (ho : off ∈ pollWords) :
      regCurrent (beginStep cfg {} n) off = regCurrent (beginStep cfg {} m) off := by
    simp only [regCurrent,readReg,regWord,beginStep,start,read off ho]
  constructor
  · rw [← h.events]
    simp only [barEvents,triggers,List.filterMap_cons,List.filterMap_nil,capture,read Reg.devCtl (by decide),
      read Reg.mmioRead (by decide),read Reg.aqDb (by decide),read Reg.txSqDb (by decide),
      read Reg.rxSqDb (by decide),read Reg.aenqHead (by decide)]
  · dsimp only
    rw [cur Reg.caps (by decide),cur Reg.devSts (by decide),cur Reg.acqTail (by decide)]
    exact h.current
  · dsimp only
    rw [cur Reg.ver (by decide),cur Reg.ctrlVer (by decide)]
    exact h.versions

private theorem idle_control (cfg : Ena.Config) (m : Ram) (i : Ena.Input) :
    serviceControl (beginStep cfg {} m) i = beginStep cfg {} m := by
  simp [serviceControl, beginStep, start]
  cases i.event <;> rfl

private theorem idle_finish (cfg : Ena.Config) (m : Ram) (i : Ena.Input) :
    finishRx (beginStep cfg {} m) i = beginStep cfg {} m := rfl

theorem Armed.io (h : Armed cfg m) (i : Ena.Input) :
    applyBar0Writes cfg {} m i = beginStep cfg {} m := by
  obtain ⟨h₁,h₂,h₃⟩ := h.current
  obtain ⟨ver,ctrlVer⟩ := h.versions
  unfold applyBar0Writes
  simp only [h.events,prepareService,List.foldl_nil,idle_control,idle_finish,
    List.foldl_cons,ver,ctrlVer,h₁,h₂,h₃,↓reduceIte]
  rfl

private theorem idle_scratch (cfg : Ena.Config) (m : Ram) (w : RxWrite) :
    writeRxBuffer (start cfg {} m) w = start cfg {} m := by
  unfold writeRxBuffer
  split <;> rfl

private theorem idle_fragments (cfg : Ena.Config) (m : Ram) (f : ByteArray)
    (parts : List RxPart) (delay : Bool) :
    receiveParts (start cfg {} m) f parts delay = none := by
  have hempty : (decide (2 ≤ parts.length) &&
      decide (parts.length ≤ (start cfg {} m).nic.ctrl.rxPool.length)) = false := by
    change (decide (2 ≤ parts.length) && decide (parts.length ≤ 0)) = false
    by_cases h : 2 ≤ parts.length
    · simp [show ¬ parts.length ≤ 0 by omega]
    · simp [h]
  unfold receiveParts
  rw [hempty]
  rfl

private theorem idle_receive (cfg : Ena.Config) (m : Ram) (f : ByteArray) (i : Ena.Input) :
    (receive i (start cfg {} m) f).getD (start cfg {} m) = start cfg {} m := by
  unfold receive
  by_cases h : (! (start cfg {} m).nic.resetting && decide (f.size > 0) &&
      decide (f.size < 65536)) = true
  · rw [h]
    cases i.rxAction f with
    | ignore | deliver => rfl
    | bufferOnly first count =>
      by_cases h' : (decide (count > 0) && decide (first + count ≤ f.size)) = true
      · simp only [h',idle_scratch]
        rfl
      · simp only [Bool.eq_false_iff.mpr h']
        rfl
    | fragments parts =>
      simp only [idle_fragments]
      rfl
  · rw [Bool.eq_false_iff.mpr h]
    rfl

theorem idle_rx (cfg : Ena.Config) (m : Ram) (frame : Option ByteArray) (i : Ena.Input) :
    Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg {} m frame i = beginStep cfg {} m := by
  have scratch (ws : List RxWrite) :
      ws.foldl writeRxBuffer (start cfg {} m) = start cfg {} m := by
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.foldl_cons,idle_scratch,ih]
  unfold Kernel.Proofs.Checked.Ena.deliverAsyncRx
  rw [scratch]
  cases frame with
  | none => rfl
  | some f => exact idle_receive cfg m f i

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState} {t : BusCpu}

structure Idle (b : PlatformState) (m : Ram) (out : PlatformState × StepObs) : Prop where
  mmio : out.2.mmioWrites = []
  tx : out.2.txFrames = []
  rx : out.2.rxFrames = []
  journal : out.2.deviceJournal = []
  ram : out.1.cpu.external = m
  nic : out.1.nic = b.nic
  cursor : out.1.rxCursor = b.rxCursor

theorem idle_armed (dev : b.nic.dev = {}) (armed : Armed b.nic.cfg b.cpu.external)
    (cpu : Frame (PollByte b.nic.cfg) b.cpu.external t.external.ram) :
    Idle b t.external.ram (complete e b t) := by
  have io : applyBar0Writes b.nic.cfg b.nic.dev t.external.ram (e.nicInput b.stepNum) =
      beginStep b.nic.cfg {} t.external.ram := by
    rw [dev]
    exact (armed.frame cpu).io _
  let x := applyBar0Writes b.nic.cfg b.nic.dev t.external.ram (e.nicInput b.stepNum)
  have rx : Kernel.Proofs.Checked.Ena.deliverAsyncRx b.nic.cfg x.nic x.ram (e.rxFrames b.stepNum) (e.nicInput b.stepNum) =
      beginStep b.nic.cfg {} x.ram := by
    unfold x
    rw [io]
    exact idle_rx _ _ _ _
  constructor
  · exact congrArg Kernel.Proofs.Checked.Ena.Step.mmioWrites io
  · exact congrArg Kernel.Proofs.Checked.Ena.Step.txFrames io
  · exact congrArg Kernel.Proofs.Checked.Ena.Step.rxFrames rx
  · change x.journal ++
        (Kernel.Proofs.Checked.Ena.deliverAsyncRx b.nic.cfg x.nic x.ram (e.rxFrames b.stepNum) (e.nicInput b.stepNum)).journal = []
    rw [congrArg Kernel.Proofs.Checked.Ena.Step.journal rx,show x.journal = [] from congrArg Kernel.Proofs.Checked.Ena.Step.journal io]
    rfl
  · exact (congrArg Kernel.Proofs.Checked.Ena.Step.ram rx).trans (congrArg Kernel.Proofs.Checked.Ena.Step.ram io)
  · exact congrArg (NicState.mk b.nic.cfg) ((congrArg Kernel.Proofs.Checked.Ena.Step.nic rx).trans dev.symm)
  · change b.rxCursor + (Kernel.Proofs.Checked.Ena.deliverAsyncRx b.nic.cfg x.nic x.ram
        (e.rxFrames b.stepNum) (e.nicInput b.stepNum)).rxFrames.length = _
    rw [congrArg Kernel.Proofs.Checked.Ena.Step.rxFrames rx]
    rfl

variable [Kernel.Proofs.NetworkConfig]

omit [Kernel.Proofs.NetworkConfig] in
theorem idle_poll (cold : Cold w b)
    (cpu : Frame (PollByte b.nic.cfg) b.cpu.external t.external.ram) :
    Idle b t.external.ram (complete e b t) :=
  idle_armed cold.idle cold.image.armed cpu

omit [Kernel.Proofs.NetworkConfig] in
theorem idle (cold : Cold w b) (cpu : Frame b.nic.cfg.bar0Range.contains b.cpu.external t.external.ram) :
    Idle b t.external.ram (complete e b t) :=
  idle_poll cold (cpu.mono (poll_bar _))

omit [Kernel.Proofs.NetworkConfig] in
theorem Cold.support (cold : Cold w b) (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external m) :
    Frame b.nic.cfg.bar0Range.contains b.cpu.external m := by
  apply cpu.mono
  intro p hp
  unfold Ena.Config.bar0Range at hp
  rw [cold.bar] at hp
  exact .inr hp

omit [Kernel.Proofs.NetworkConfig] in
theorem preserve_bar (cold : Cold w b)
    (cpu : Frame b.nic.cfg.bar0Range.contains b.cpu.external t.external.ram) :
    Cold w (complete e b t).1 := by
  have h := idle (e := e) cold cpu
  constructor
  · rw [h.nic]; exact cold.mac
  · rw [h.nic]; exact cold.bar
  · rw [h.nic]; exact cold.dma
  · rw [h.nic]; exact cold.idle
  · rw [h.nic,h.ram]; exact cold.image.frame cpu
  · exact h.cursor.trans cold.cursor

omit [Kernel.Proofs.NetworkConfig] in
theorem bar_support (hw : valid w) (cfg : Ena.Config) {r : Ram}
    (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m r) : Frame cfg.bar0Range.contains m r := by
  apply cpu.mono
  intro p hp
  unfold Ena.Config.bar0Range at hp
  unfold NicMemory
  rw [bar_base] at hp
  rw [nic_addr hw]
  exact .inr hp

omit [Kernel.Proofs.NetworkConfig] in
theorem preserve (hw : valid w) (cold : Cold w b)
    (cpu : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external t.external.ram) :
    Cold w (complete e b t).1 := by
  exact preserve_bar cold (bar_support hw _ cpu)

end Kernel.Proofs.Direct.Service
