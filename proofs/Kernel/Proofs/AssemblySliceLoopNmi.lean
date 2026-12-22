import Kernel.Proofs.AssemblySliceLoop
import Kernel.Proofs.FlowCertAssemblyPidGuards
import Kernel.Proofs.FlowCertAssemblyUserGetpid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly.Slice
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable
open SlotModel.Schedule (successor)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k j : Nat} {i : Fin 16} {entry sp : Addr}

theorem FreshPeer.through (h : FreshPeer i x entry sp) (u : User w e sig b k x i)
    (path : Span e sig (UserRun.UserEdge w e sig b i) k x j y) : FreshPeer i y entry sp := by
  have run : ProcessRun.field y (successor i) ProcessRun.lm.procStateOff =
      ProcessRun.field x (successor i) ProcessRun.lm.procStateOff :=
    ProcessRun.role_eq (u.requestRoles path) (successor i) (by decide) (by decide)
  exact ⟨(UserRun.UserEdge.fpuOwner path u.cpu).trans h.owned,run.trans h.run,
    UserRun.UserEdge.savedContext path u.cpu h.context,h.ipLow,h.spLow⟩

def LoopStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Fin 16) : Check := fun k x y o =>
  UserRun.UserEdge w e sig b i k x y o ∨ Tick w e sig b k x y o

def LoopReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Fin 16) (entry sp : Addr) : Resume.Post := fun l y =>
  ∃ j ip, Reentered w e sig b j 3 i ip entry sp l y

def PidCode (i : Fin 16) (x : PlatformState) : Prop :=
  userMappedByte x.cpu.external x.cpu.RIP.toNat 0xb8 i ∧
  userMappedByte x.cpu.external (x.cpu.RIP+1).toNat 31 i ∧
  userMappedByte x.cpu.external (x.cpu.RIP+2).toNat 0 i ∧
  userMappedByte x.cpu.external (x.cpu.RIP+3).toNat 0 i ∧
  userMappedByte x.cpu.external (x.cpu.RIP+4).toNat 0 i ∧
  userMappedByte x.cpu.external (x.cpu.RIP+5).toNat 0x0f i ∧
  userMappedByte x.cpu.external (x.cpu.RIP+6).toNat 5 i

theorem LoopReturn.saved (out : LoopReturn w e sig b i entry sp j y) :
    FxState.ValidSlot y.cpu.external i := by
  obtain ⟨_,_,_,_,_,_,saved,_⟩ := out
  exact saved

theorem LoopReturn.next (out : LoopReturn w e sig b i entry sp j y) :
    Here w e sig b j y ∧ LaterUser w e sig b j y (successor i) ∧ Later w e sig b j y := by
  obtain ⟨_,_,_,_,_,_,_,post⟩ := out
  exact post

end Kernel.Proofs.Direct.Assembly.Slice
