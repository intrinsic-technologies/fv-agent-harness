import Kernel.Proofs.SlotModelSyscall
import Kernel.Proofs.SlotModelContext
import Kernel.Proofs.DescriptorReadGdt
import Kernel.Proofs.UserInstrFull
import Kernel.Proofs.UserRunDispatch

variable [Kernel.Proofs.NetworkConfig]

noncomputable section

namespace Kernel.Proofs.Direct.SlotModel
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

namespace Entry

def start (s : BusCpu) := UserRun.decoderInput (resetStepFields s)

def scanned (s : BusCpu) (n : Nat) :=
  finishDecoded false (afterFetches (start s) n)

def output (s : BusCpu) (n : Nat) (ip : Addr) :=
  UserRun.clearShadow (SysTransition.enter (scanned s n) ip)

def next (e : PlatformEnv) (b : PlatformState) (n : Nat) (ip : Addr) :=
  (complete e b (output (input e b) n ip)).1

structure Source (w : InitialWorld) (e : PlatformEnv) (i : Fin 16) (b : PlatformState) : Prop where
  world : valid w
  env : EnvValid c6iMetalLayout e
  slot : UserState.OnSlot i b
  dispatch : UserRun.Dispatch (input e b)
  fetch : UserInstr.FullReady (start (input e b))
  free : b.cpu.Event_Blocked.NMI_BLOCKED = false
  single : b.cpu.Debug_Single_Step_Trap_Detected = false
  task : b.cpu.Debug_Task_Switch_Trap_Detected = false
  breakpoint : b.cpu.Debug_Breakpoint_Trap_Detected = false
  busLock : b.cpu.Debug_Bus_Lock_Trap_Detected = false
  msr : b.cpu.«MSRLIST::In_Process» = false
  code : Immutable b.cpu.external
  present : Present b.cpu.external
  backed : InterruptFrame.Backed b.cpu.external
  precise : Service.Precise w b
  dma : b.nic.cfg.dma = c6iMetalLayout.nicDma
  bar : b.nic.cfg.mmioBase = w.nicMmioBase

variable {w : InitialWorld} {e : PlatformEnv} {i : Fin 16} {b : PlatformState}
variable {s : BusCpu} {n : Nat} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem finish (s : BusCpu) (n : Nat) (ip : Addr) :
    UserRun.normalExit s (SysTransition.enter (scanned s n) ip) = output s n ip := by
  unfold UserRun.normalExit
  split
  · rfl
  · rename_i clear
    have mov := Bool.eq_false_iff.mpr clear
    have same : {s.Event_Blocked with MOVSS_BLOCKING := false} = s.Event_Blocked := by
      rw [← mov]
    change SysTransition.enter (scanned s n) ip =
      {SysTransition.enter (scanned s n) ip with
        Event_Blocked := {s.Event_Blocked with MOVSS_BLOCKING := false}}
    rw [same]
    rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem flags (f : Addr) (vm : (Runtime.setSlice f 16 1 0).extractLsb' 17 1 = 0) :
    let r := SysTransition.entryFlags (Runtime.setSlice f 16 1 0)
    r.extractLsb' 8 1 = 0 ∧ r.extractLsb' 16 1 = 0 ∧
      r.extractLsb' 14 1 = 0 ∧ r.extractLsb' 17 1 = 0 := by
  have rf : (Runtime.setSlice f 16 1 0).extractLsb' 16 1 = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have eq : j = 0 := by omega
    subst j
    rw [BitVec.getLsbD_extractLsb',Nat.add_zero,getLsbD_setSlice_one_self _ _ _ (by decide)]
    rfl
  generalize Runtime.setSlice f 16 1 0 = v at *
  dsimp only [SysTransition.entryFlags]
  bv_kernel

theorem Source.hardware (h : Source w e i b) (n : Nat) :
    UserState.Hardware (bindAt e b) i (scanned (input e b) n) := by
  have k := h.slot.hardware h.env
  have m := k.machine
  have t := k.tables
  exact ⟨k.root,⟨⟨m.cr0,m.pat,m.deft,m.fixed,m.base,m.mask⟩,m.env,m.cr4,m.nxe,m.lme,m.lma,m.cr3⟩,
    k.focus,⟨t.gdtr,t.idtr,t.tr,t.ldtr,t.installed⟩,k.flat,k.cpl,k.debug⟩

end Entry
end Kernel.Proofs.Direct.SlotModel
