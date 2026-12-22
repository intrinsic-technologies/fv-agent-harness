import Kernel.Proofs.ScheduleRunIdlePlans
import Kernel.Proofs.ScheduleRunRoundDrive
import Kernel.Proofs.ScheduleRunRoundStop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {x y : View} {first : Nat} {ret : Addr} {m t : Ram} {i : Fin 16} {p : Addr}

def IdleOutside (p : Addr) : Prop := Inputs p ∧ ¬ Window 0x123fec0 136 p

omit [Kernel.Proofs.NetworkConfig] in
theorem IdleOutside.held (hp : HeldBytes i p) : IdleOutside p := by
  have := hp.offStack
  exact ⟨hp.input,by unfold Window; omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem stateWord.idle (fr : Frame IdleOutside m t) (v : Fin 16) :
    stateWord t v = stateWord m v :=
  fr.load (n := 32) ((ParkedBytes.state v).mono fun _ hp => IdleOutside.held (HeldBytes.ofParked hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem roundCost.idle (fr : Frame IdleOutside m t) (first left n : Nat) :
    roundCost first t left n = roundCost first m left n := by
  induction left generalizing n with
  | zero => rfl
  | succ left ih =>
    rw [roundCost,roundCost,stateWord.idle fr,ih]

omit [Kernel.Proofs.NetworkConfig] in
theorem idle_jump (h : IdlePoll ret x) :
    Cert 4 x (fun y => y.pc = 0x208510 ∧ y.regs[4] = 0x123fef8 ∧ y.regs[3] = stackTF ∧
      y.ram = memStore x.ram 0x123fef0 x.regs[5]) := by
  have pc : x.pc = 0x201e60 := h.pc.trans idle_pin
  apply Cert.atPc pc
  slot_step ip201e60 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip201e61 with [h.sp]
  slot_step ip201e64 with [h.sp]
  · slot_guard [h.sp]
  slot_step ip201e65 with []
  apply Cert.done
  exact ⟨rfl,by simp,by simpa using h.tf,by simp⟩

def idleSave (x : View) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore x.ram
    0x123fef0 x.regs[5]) 0x123fee8 x.regs[15]) 0x123fee0 x.regs[14])
    0x123fed8 x.regs[13]) 0x123fed0 x.regs[12]) 0x123fec8 x.regs[3]

def idleScanStack (x : View) : Ram := memStore (idleSave x) 0x123fec0 (scanBase x.ram)

omit [Kernel.Proofs.NetworkConfig] in
theorem idleScanStack_frame (x : View) :
    Frame (fun p => ¬Window 0x123fec0 136 p) x.ram (idleScanStack x) := by
  direct_frame [idleScanStack,idleSave]

structure IdleSaved (x y : View) : Prop where
  pc : y.pc = 0x208521
  sp : y.regs[4] = 0x123feb0
  bp : y.regs[5] = 0x123fef0
  ram : y.ram = idleSave x

omit [Kernel.Proofs.NetworkConfig] in
theorem idle_enter (pc : x.pc = 0x208510) (sp : x.regs[4] = 0x123fef8) :
    Cert 8 x (IdleSaved x) := by
  apply Cert.atPc pc
  slot_step ip208510 with [sp]
  · slot_guard [sp]
  slot_step ip208511 with [sp]
  slot_step ip208514 with [sp]
  · slot_guard [sp]
  slot_step ip208516 with [sp]
  · slot_guard [sp]
  slot_step ip208518 with [sp]
  · slot_guard [sp]
  slot_step ip20851a with [sp]
  · slot_guard [sp]
  slot_step ip20851c with [sp]
  · slot_guard [sp]
  slot_step ip20851d with [sp]
  apply Cert.done
  exact ⟨rfl,by simp,by simp,by simp [idleSave]⟩

structure IdleReady (x y : View) : Prop where
  pc : y.pc = 0x208530
  sp : y.regs[4] = 0x123feb0
  bp : y.regs[5] = 0x123fef0
  base : y.regs[6] = scanBase x.ram
  count : y.regs[12] = 0
  ram : y.ram = idleScanStack x

omit [Kernel.Proofs.NetworkConfig] in
theorem idle_seed (h : IdleSaved x y) : Cert 4 y (IdleReady x) := by
  have rd : memLoad y.ram 0x20d1f0 32 = memLoad x.ram 0x20d1f0 32 := by
    rw [h.ram]
    direct_readback [idleSave]
  apply Cert.atPc h.pc
  slot_step ip208521 with []
  · exact currentSlot.mono fun _ hp => hp.input
  slot_step ip208527 with []
  slot_step ip208529 with [Direct.PrepCert.Form.xor32X]
  slot_step ip20852c with [h.bp]
  · slot_guard [h.bp]
  apply Cert.done
  refine ⟨rfl,by simpa using h.sp,by simpa using h.bp,?_,by simp,?_⟩
  · simp [scanBase]
    exact congrArg (fun v : BitVec 32 => (v + 1).setWidth 64) rd
  · simp [idleScanStack,scanBase]
    change memStore y.ram 0x123fec0 (scanBase y.ram) =
      memStore (idleSave x) 0x123fec0 (scanBase x.ram)
    rw [scanBase,scanBase,rd,h.ram]

omit [Kernel.Proofs.NetworkConfig] in
theorem idle_scan_start (pc : x.pc = 0x208510) (sp : x.regs[4] = 0x123fef8) :
    Cert 12 x (IdleReady x) :=
  (idle_enter pc sp).bind (m := 4) fun _ h => idle_seed h

open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Registry.PC.Mx (mark unchanged)

omit [Kernel.Proofs.NetworkConfig] in
theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.idle_jump
    (h : IdlePoll ret x) :
    Registry.PC.Journal.Cert 4 x (fun y => y.pc = 0x208510 ∧ y.regs[4] = 0x123fef8 ∧
      y.regs[3] = stackTF ∧ y.ram = memStore x.ram 0x123fef0 x.regs[5]) := by
  have pc : x.pc = 0x201e60 := h.pc.trans idle_pin
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip201e60 rfl unchanged) with [h.sp]
  · slot_guard [h.sp]
  · exact Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip201e61 rfl unchanged) with [h.sp]
  slot_avoid_step (mark _ _ ip201e64 rfl unchanged) with [h.sp]
  · slot_guard [h.sp]
  refine AvoidCert.jump (mark _ _ ip201e65 rfl unchanged) 0x208510 (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  exact ⟨rfl,by simp,by simpa using h.tf,by simp⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.idle_enter
    (pc : x.pc = 0x208510) (sp : x.regs[4] = 0x123fef8) :
    Registry.PC.Journal.Cert 8 x (IdleSaved x) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (mark _ _ ip208510 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip208511 rfl unchanged) with [sp]
  slot_avoid_step (mark _ _ ip208514 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip208516 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip208518 rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip20851a rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip20851c rfl unchanged) with [sp]
  · slot_guard [sp]
  · exact Registry.PC.Journal.above (by decide) (by decide)
  slot_avoid_step (mark _ _ ip20851d rfl unchanged) with [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  apply AvoidCert.done
  exact ⟨rfl,by simp,by simp,by simp [idleSave]⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem _root_.Kernel.Proofs.Registry.PC.Journal.Checked.SlotModel.Schedule.idle_seed
    (h : IdleSaved x y) : Registry.PC.Journal.Cert 4 y (IdleReady x) := by
  have rd : memLoad y.ram 0x20d1f0 32 = memLoad x.ram 0x20d1f0 32 := by
    rw [h.ram]
    direct_readback [idleSave]
  apply AvoidCert.atPc h.pc
  slot_avoid_step (mark _ _ ip208521 rfl unchanged) with []
  · exact currentSlot.mono fun _ hp => hp.input
  slot_avoid_step (mark _ _ ip208527 rfl unchanged) with []
  slot_avoid_step (mark _ _ ip208529 rfl unchanged) with [Direct.PrepCert.Form.xor32X]
  slot_avoid_step (mark _ _ ip20852c rfl unchanged) with [h.bp]
  · slot_guard [h.bp]
  · exact Registry.PC.Journal.above (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,by simpa using h.sp,by simpa using h.bp,?_,by simp,?_⟩
  · simp [scanBase]
    exact congrArg (fun v : BitVec 32 => (v + 1).setWidth 64) rd
  · simp [idleScanStack,scanBase]
    change memStore y.ram 0x123fec0 (scanBase y.ram) =
      memStore (idleSave x) 0x123fec0 (scanBase x.ram)
    rw [scanBase,scanBase,rd,h.ram]

omit [Kernel.Proofs.NetworkConfig] in
theorem idle_round (h : IdlePoll ret x) :
    Cert 16 x (fun z => InScan true (scanFirst x.ram) 0 ret z ∧ Frame IdleOutside x.ram z.ram) := by
  apply Cert.bind (m := 12) (idle_jump h)
  rintro y ⟨pc,sp,tf,mem⟩
  have pushed : Frame (fun p => ¬Window 0x123fec0 136 p) x.ram y.ram := by
    rw [mem]
    direct_frame []
  have base : scanBase y.ram = bump (scanFirst x.ram) := by
    have eq : scanBase y.ram = scanBase x.ram := by
      unfold scanBase
      direct_readback [mem]
    simpa only [scanFirst,bump,BitVec.ofNat_toNat,BitVec.setWidth_eq] using eq
  apply (idle_scan_start pc sp).weaken
  intro z r
  have fr : Frame IdleOutside x.ram z.ram := by
    rw [r.ram]
    exact (pushed.trans (idleScanStack_frame y)).mono fun _ hp => hp.2
  refine ⟨⟨⟨r.pc,r.base.trans base,r.count⟩,r.sp,r.bp,⟨?_,?_,?_,?_,?_⟩⟩,fr⟩
  · rw [r.ram]
    direct_readback [idleScanStack,idleSave,mem]
    exact h.outer
  · change memLoad z.ram 0x123fec0 64 = _
    rw [r.ram,idleScanStack,word64_at,base]
  · change memLoad z.ram 0x123fec8 64 = stackTF
    rw [r.ram]
    direct_readback [idleScanStack,idleSave,tf]
  · change memLoad z.ram 0x123fef8 64 = 0x201f15
    rw [r.ram]
    direct_readback [idleScanStack,idleSave,mem]
    exact h.back
  intro _
  refine ⟨?_,?_⟩
  · rw [r.ram]
    direct_readback [idleScanStack,idleSave,mem]
    exact h.save
  · rw [r.ram]
    direct_readback [idleScanStack,idleSave,mem]
    exact h.resume

omit [Kernel.Proofs.NetworkConfig] in
theorem try_idle (h : IdlePoll ret x) (seed : scanFirst x.ram = first) :
    Cert (16 + roundCost first x.ram 16 0) x (fun z =>
      Tried true first 0 ret z ∧ Frame IdleOutside x.ram z.ram) := by
  apply Cert.bind (idle_round h)
  rintro y ⟨cursor,fr⟩
  rw [seed] at cursor
  rw [← roundCost.idle fr]
  apply (test_rest cursor (by decide)).weaken
  rintro z ⟨result,mem⟩
  exact ⟨result,by rw [mem]; exact fr⟩

end Kernel.Proofs.Direct.SlotModel.Schedule

namespace Kernel.Proofs.Registry.PC.Journal
set_option maxRecDepth 8192
set_option maxHeartbeats 360000
registry_journal SlotModel.Schedule.try_idle
end Kernel.Proofs.Registry.PC.Journal

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Direct.Schedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 340000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {k first : Nat} {ret : Addr} {b : PlatformState}

structure IdleFrame (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (l : Nat) (b c : PlatformState) : Prop where
  ready : Ready w e c
  kernel : KernelState c
  kept : Kept b c
  data : DataKept b c
  prior : UserRun.Prior sig l c
  frame : Frame IdleOutside b.cpu.external c.cpu.external
  preserved : ∀ u, Preserved u b.cpu.external c.cpu.external

end Kernel.Proofs.Direct.SlotModel.Schedule
