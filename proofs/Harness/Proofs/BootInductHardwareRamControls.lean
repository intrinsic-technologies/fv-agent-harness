import Harness.Spec.Platform.BusChunks
import Harness.Proofs.BusImage
import X86Proofs.Step.FetchImm
import Harness.Proofs.BusPhysical
import X86Proofs.Instructions.Mov.Triple
import X86Proofs.Instructions.Xor.Generated.RR.Triple
import X86Proofs.Instructions.Shr.Generated.R.Triple
import Harness.Proofs.IrqView
import Harness.Proofs.PipeStackStores
import Harness.Proofs.BootInductHardwareState
import Harness.Proofs.BootInductStorageFirst
import Harness.Proofs.WitnessRamCacheBoot
import Harness.Proofs.IrqReleaseErased

set_option autoImplicit false
set_option maxRecDepth 24576
set_option maxHeartbeats 3300000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.BootInduct.ReturnSlot
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Execution Harness.Spec.Runtime Low Device
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open Witness.Entry
open scoped X86.Machine.Hardware

variable {r : KernelRun} {k : Nat} {v : Irq.View}

structure Mode {σ : Type} (s : X86.State σ) : Prop where
  cr3 : s.CR3 = c6iMetalLayout.kernelPml4
  cr4 : s.CR4 = 0x620
  lme : s.IA32_EFER.LME = 1
  lma : s.IA32_EFER.LMA = 1
  dr7 : s.DR7 = 0x400
  aet : s.AET_EVENT_CTRL.ENABLE = 0
  kernel : s.CPL = 0
  cs : s.CS = codeCache 8
  ss : s.SS = stackCache 0x10
  ds : s.DS = mkNullSeg false
  active : s.Thread_Status = .THREAD_ACTIVE
  sti : s.Event_Blocked.STI_BLOCKING = false
  movss : s.Event_Blocked.MOVSS_BLOCKING = false
  single : s.Debug_Single_Step_Trap_Detected = false
  task : s.Debug_Task_Switch_Trap_Detected = false
  breakpt : s.Debug_Breakpoint_Trap_Detected = false
  bus : s.Debug_Bus_Lock_Trap_Detected = false
  tf : s.RFLAGS.TF = 0
  rf : s.RFLAGS.RF = 0
  repeated : s.Repeat_String_Operation = false
  msr : s.«MSRLIST::In_Process» = false

structure Controls {σ : Type} (s : X86.State σ) : Prop extends Registers s, Mode s

private theorem loaded {w : InitialWorld} {e : PlatformEnv} {s : PlatformState}
    {art : KernelArtifact} {m : Ram} (hw : w.ValidFor large.layout large.netCfg)
    (h : bootStateWithRam art w e m = some s) : Controls s.cpu := by
  unfold bootStateWithRam at h
  rw [hw.2.1] at h
  split at h
  · contradiction
  split at h
  · contradiction
  cases h
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,(by show RFLAGS_Type.TF 2 = 0; decide),
    (by show RFLAGS_Type.RF 2 = 0; decide),rfl,rfl⟩⟩

theorem initialControls (r : KernelRun) : Controls (r.state 0).cpu :=
  loaded (art := large) (e := r.env) (s := r.initial)
    (m := Boot.backing r.world.layout r.world.bootHandoff.byte) r.boot.1 r.boot.2.2

end JobChannel.HTTPS.Agent.BootInduct.ReturnSlot
