import Harness.Proofs.ProcessSlotCore
import Kernel.Proofs.MulForm

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

abbrev ImulLoadImmStep : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live}
    {known : Nat → Bool}
    (rex : UInt8) (_ : RexWPrefix rex.toBitVec) (reg : BitVec 3) (am : AddrMode)
    (_ : am.Valid) (_ : rexX rex.toBitVec = am.rexX) (_ : rexB rex.toBitVec = am.rexB)
    (imm : BitVec 32),
    Kernel.Spec.Guarantees.Booted pin w e b →
    CoveredPrefix e sig b (j+1) →
    User (traceWith e sig b) j p →
    UserStep e sig (traceWith e sig b) p j →
    ((steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event) →
    ExecClear (traceWith e sig b j).cpu →
    (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p →
    WindowMapped live p (traceWith e sig b j).cpu.external →
    @Harness.Spec.Controller.SlotReadyToStep guest home live s →
    Agree p known s (traceWith e sig b j) →
    CodeAt s (rex :: 0x69 :: am.modrm reg :: (am.tail ++ immBytes 32 imm)) →
    DataLoadPre s.RIP (fun u => am.addr u (offsetBy s.RIP (7 + am.tail.length))) 8 s →
    stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p (after known (imulR64M64Imm32Effect s.RIP (7 + am.tail.length)
      (gprNumber 0 (rexR rex.toBitVec) reg) am imm s)) t (traceWith e sig b (j+1))

end Harness.Proofs.ProcessSlotTransport
