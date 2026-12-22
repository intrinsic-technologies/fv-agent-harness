import Kernel.Proofs.RunGuardFirst
import Kernel.Proofs.RunNmiLaunch
import Kernel.Proofs.FlowCertAssemblyUserMapped
import Kernel.Proofs.UserRunRequestAt

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

def RequestBytes (x : PlatformState) : Prop :=
  userMappedByte x.cpu.external x.cpu.RIP.toNat 0xb8 0 ∧
  userMappedByte x.cpu.external (x.cpu.RIP + 1).toNat 31 0 ∧
  userMappedByte x.cpu.external (x.cpu.RIP + 2).toNat 0 0 ∧
  userMappedByte x.cpu.external (x.cpu.RIP + 3).toNat 0 0 ∧
  userMappedByte x.cpu.external (x.cpu.RIP + 4).toNat 0 0 ∧
  userMappedByte x.cpu.external (x.cpu.RIP + 5).toNat 0x0f 0 ∧
  userMappedByte x.cpu.external (x.cpu.RIP + 6).toNat 5 0

def RequestNumber (x : PlatformState) : Prop :=
  regRax x.cpu = 31 ∧ userMappedByte x.cpu.external x.cpu.RIP.toNat 0x0f 0 ∧
    userMappedByte x.cpu.external (x.cpu.RIP + 1).toNat 5 0

def FirstDevice (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (k : Nat) (x : PlatformState) : Prop :=
  ∃ up : Bool, if up then RunService.Managed e sig b 0 k x else RunService.Unused e sig b k x

structure RequestAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (k : Nat) (x : PlatformState) : Prop where
  user : Assembly.User w e sig b k x 0
  device : FirstDevice e sig b k x
  prior : ∃ i a, Assembly.Chosen FirstStop w e sig b i a ∧
    Span e sig (UserRun.UserEdge w e sig b 0) i a k x
  single : x.cpu.Debug_Single_Step_Trap_Detected = false
  tf : x.cpu.RFLAGS.extractLsb' 8 1 = 0

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k : Nat} {o r : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem FirstDevice.init (d : FirstDevice e sig b k x) :
    RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x :=
  by
    obtain ⟨up,m⟩ := d
    cases up
    · exact .inl m
    · change RunService.Managed e sig b 0 k x at m
      exact .inr ⟨0,m.toMarked⟩

theorem FirstDevice.after (d : FirstDevice e sig b k x) (p : Assembly.Here w e sig b k x)
    (u : UserRun.AtUser w sig k 0 x) (tr : UserRun.Transition w e sig b k x 0 y o)
    (log : UserRun.UserEdge w e sig b 0 k x y o) : FirstDevice e sig b (k+1) y := by
  obtain ⟨up,m⟩ := d
  exact ⟨up,tr.launchDevice p u up m log⟩

theorem RequestAt.start (h : Assembly.Chosen FirstStop w e sig b k x) :
    RequestAt w e sig b k x := by
  obtain ⟨up,_,_,out,d⟩ := h.2.landing
  obtain ⟨single,tf⟩ := RunNmi.firstDebug out
  exact ⟨h.1,⟨up,d⟩,⟨k,x,h,.zero _ _⟩,single,tf⟩

theorem RequestAt.resumeCode (h : RequestAt w e sig b k x)
    (irq : RunNmi.UserRoundTrip 0 w e sig k x y z o r)
    (code : RequestBytes x ∨ RequestNumber x) : RequestBytes z ∨ RequestNumber z := by
  obtain ⟨rip,ax,_,_,bytes⟩ := irq.retry h.user.cpu
  simpa only [RequestBytes,RequestNumber,bytes,rip,ax] using code

theorem RequestAt.loaded (h : RequestAt w e sig b k x) (p : Assembly.Here w e sig b k x)
    (tr : UserRun.Transition w e sig b k x 0 y o)
    (log : UserRun.UserEdge w e sig b 0 k x y o)
    (u : Assembly.User w e sig b (k+1) y 0)
    (single : y.cpu.Debug_Single_Step_Trap_Detected = false)
    (tf : y.cpu.RFLAGS.extractLsb' 8 1 = 0) : RequestAt w e sig b (k+1) y := by
  obtain ⟨i,a,start,path⟩ := h.prior
  exact ⟨u,h.device.after p h.user.cpu tr log,⟨i,a,start,path.snoc tr.edge log⟩,single,tf⟩

end Kernel.Proofs.Direct.RunGuardCold
