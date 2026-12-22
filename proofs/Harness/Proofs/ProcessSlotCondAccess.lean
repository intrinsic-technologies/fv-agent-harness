import Harness.Proofs.ProcessSlotCondMemSpec
import Harness.Proofs.ProcessSlotStoreSpec
import Harness.Proofs.ProcessPinned

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs X86.UserProcess
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User)
open Kernel.Proofs.Direct (pin input bindAt BusCpu)
open Kernel.Proofs.Direct.UserStepBus (userLayout userFetchModel)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {home : Window.Home} {live : Window.Present}

structure CondAccess (live : Window.Present) (p : Fin 16) (u : BusCpu) (am : AddrMode)
    (bytes : List UInt8) : Prop where
  backed : Kernel.Proofs.Direct.UserRun.SlotBacked u.external.ram p
  sc : (if am.isStack = true then u.SS else u.DS).is_code.isSome
  sm : (if am.isStack = true then u.SS else u.DS).is_64bit_mode_data_segment.isSome
  ss : (if am.isStack = true then u.SS else u.DS).is_stack.isSome
  code : @CodeIn Uart.Bus _ (userLayout live p) (codeRange u.RIP bytes) u

theorem condAccess {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s : Virtual.Cpu home live}
    {known : Nat → Bool} {bytes : List UInt8} (am : AddrMode)
    (boot : Kernel.Spec.Guarantees.Booted pin w e b)
    (cov : CoveredPrefix e sig b (j+1))
    (user : User (traceWith e sig b) j p)
    (event : (steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event)
    (clear : ExecClear (traceWith e sig b j).cpu)
    (mapped : WindowMapped live p (traceWith e sig b j).cpu.external)
    (agree : Agree p known s (traceWith e sig b j))
    (code : CodeAt s bytes) :
    let x := steppedWith e sig b j
    (letI : Bindings := bindAt e x
     letI := userFetchModel live p
     Kernel.Proofs.Direct.IRQ.Armed (input e x)) ∧
    CondAccess live p (input e x) am bytes := by
  intro x
  obtain ⟨armed,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  refine ⟨armed,?_,?_,?_,?_,?_⟩
  · intro q hq
    show (PhysicalMemory.read (raiseSignal (sig j) (traceWith e sig b j)).cpu.external q).isSome = true
    rw [raise_external]
    exact backed q hq
  · split
    · exact h.ssCode
    · show x.cpu.DS.is_code.isSome = true
      rw [h.segments.dsRole.code]; rfl
  · split
    · exact h.ssData
    · show x.cpu.DS.is_64bit_mode_data_segment.isSome = true
      rw [h.segments.dsRole.data]; rfl
  · split
    · show x.cpu.SS.is_stack.isSome = true
      rw [h.roles.stack]; rfl
    · show x.cpu.DS.is_stack.isSome = true
      rw [h.segments.dsRole.stack]; rfl
  · have rb : RegAgree known s (input e x) := ax.regs.bus _
    rw [← rb.rip]
    exact codeIn_bus (st := e.uartStatus x.stepNum) ax code

theorem RegAgree.condAddr {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ]
    {s : X86.State σ} {u : X86.State τ} {known : Nat → Bool}
    (h : RegAgree known s u) (am : AddrMode) (len : Nat) :
    am.addrAt u len = am.addr s (offsetBy s.RIP len) := by
  show am.addr u (BitVec.add u.RIP (BitVec.ofNat 64 len)) = _
  rw [← h.rip]
  exact (h.addr am _).symm

end Harness.Proofs.ProcessSlotTransport
