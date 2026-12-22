import Kernel.Proofs.FlowCertAssemblyUserMove
import Kernel.Proofs.UserRunMapped
import Kernel.Proofs.RunNmiFetch

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {k l : Nat} {i : Fin 16} {o r : StepObs} {P : Invariant}

variable {S : Invariant}

theorem User.beforeFetch (src : User w e sig b k x i) (p : Here w e sig b k x)
    (single : x.cpu.Debug_Single_Step_Trap_Detected = false)
    (nmi : ∀ y z o r, RunNmi.UserRoundTrip i w e sig k x y z o r → S w e sig b (k+1) y) :
    Move S w e sig b k x ∨ UserRun.CanFetch e (raiseSignal (sig k) x) := by
  by_cases go : UserRun.TakeNmi (input e (raiseSignal (sig k) x))
  · obtain ⟨y,z,o,r,irq⟩ := RunNmi.atUserTrip src.cpu (UserRun.at_prefix p) go
    exact .inl (src.nmiMove p irq (nmi y z o r irq))
  · right
    apply RunNmi.canFetch (src.cpu.ready.toSource.raise _) go
    rcases sig k with _ | (_ | _) <;> exact single

theorem User.pidMove (src : User w e sig b k x i) (p : Here w e sig b k x)
    (init : RunService.Unused e sig b k x ∨ ∃ h, RunService.Marked e sig b h k x)
    (single : x.cpu.Debug_Single_Step_Trap_Detected = false)
    (tf : x.cpu.RFLAGS.extractLsb' 8 1 = 0)
    (b0 : userMappedByte x.cpu.external x.cpu.RIP.toNat 0xb8 i)
    (b1 : userMappedByte x.cpu.external (x.cpu.RIP + 1).toNat 31 i)
    (b2 : userMappedByte x.cpu.external (x.cpu.RIP + 2).toNat 0 i)
    (b3 : userMappedByte x.cpu.external (x.cpu.RIP + 3).toNat 0 i)
    (b4 : userMappedByte x.cpu.external (x.cpu.RIP + 4).toNat 0 i)
    (nmi : ∀ y z o r, RunNmi.UserRoundTrip i w e sig k x y z o r → S w e sig b (k+1) y)
    (next : let y := traceWith e sig b (k+1)
            let o := obsWith e sig b k
            UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
            User w e sig b (k+1) y i → y.cpu.RIP = x.cpu.RIP + 5 → regRax y.cpu = 31 →
            y.cpu.Debug_Single_Step_Trap_Detected = false → y.cpu.RFLAGS.extractLsb' 8 1 = 0 →
            (∀ va u, userMappedByte y.cpu.external va u i ↔ userMappedByte x.cpu.external va u i) →
            S w e sig b (k+1) y) : Move S w e sig b k x := by
  rcases src.beforeFetch p single nmi with out | pass
  · exact out
  obtain ⟨tr,log,cpu,pc,number,dbg,bytes⟩ :=
    src.cpu.mappedPid p pass src.system.device.boundary b0 b1 b2 b3 b4
  obtain ⟨clear,flag⟩ := dbg single tf
  exact src.normalMove p tr log cpu (userDevice p.boot init tr)
    fun u => next tr log u pc number clear flag bytes

theorem User.syscallMove (src : User w e sig b k x i) (p : Here w e sig b k x)
    (single : x.cpu.Debug_Single_Step_Trap_Detected = false)
    (b0 : userMappedByte x.cpu.external x.cpu.RIP.toNat 0x0f i)
    (b1 : userMappedByte x.cpu.external (x.cpu.RIP + 1).toNat 5 i)
    (nmi : ∀ y z o r, RunNmi.UserRoundTrip i w e sig k x y z o r → S w e sig b (k+1) y)
    (next : let y := traceWith e sig b (k+1)
            let o := obsWith e sig b k
            UserRun.Transition w e sig b k x i y o → UserRun.UserEdge w e sig b i k x y o →
            SlotModel.SysTransition.IssuedCall w e sig b k i 3 (BitVec.add x.cpu.RIP 2#64) →
            S w e sig b (k+1) y) : Move S w e sig b k x := by
  rcases src.beforeFetch p single nmi with out | pass
  · exact out
  obtain ⟨tr,log,call⟩ := src.cpu.mappedSyscall p pass
    ⟨src.cpu.ready.slot.root,src.current,src.runnable⟩ src.system.roles src.system.device.boundary b0 b1
  have pc : BitVec.add (BitVec.add x.cpu.RIP 1#64) 1#64 = BitVec.add x.cpu.RIP 2#64 :=
    BitVec.add_assoc x.cpu.RIP 1#64 1#64
  rw [pc] at call
  exact src.callMove p tr.edge log call (next tr log call)

end Kernel.Proofs.Direct.Assembly
