import Harness.Proofs.ProcessSlotCondSpec
import Harness.Proofs.ProcessSlotCore
import X86Proofs.Instructions.Cmov.Generated.RM.Triple
import X86Proofs.Instructions.Setcc.Generated.M8.Triple

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

inductive CondLoadCode (cc : BitVec 4) : List UInt8 → AddrMode → Nat → Nat → Prop where
  | cmov32 (reg : BitVec 3) (am : AddrMode) (hv : am.Valid)
      (hx : am.rexX = 0) (hb : am.rexB = 0) :
      CondLoadCode cc (0x0f :: cmovOpcode cc :: am.modrm reg :: am.tail)
        am (3 + am.tail.length) 4
  | cmov32Rex (r : UInt8) (hr : RexNoWPrefix r.toBitVec) (reg : BitVec 3)
      (am : AddrMode) (hv : am.Valid) (hx : rexX r.toBitVec = am.rexX)
      (hb : rexB r.toBitVec = am.rexB) :
      CondLoadCode cc (r :: 0x0f :: cmovOpcode cc :: am.modrm reg :: am.tail)
        am (4 + am.tail.length) 4
  | cmov64 (r : UInt8) (hr : RexWPrefix r.toBitVec) (reg : BitVec 3)
      (am : AddrMode) (hv : am.Valid) (hx : rexX r.toBitVec = am.rexX)
      (hb : rexB r.toBitVec = am.rexB) :
      CondLoadCode cc (r :: 0x0f :: cmovOpcode cc :: am.modrm reg :: am.tail)
        am (4 + am.tail.length) 8

def CondLoadStep : Prop :=
  ∀ [guest : Bindings] {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j : Nat} {p : Fin 16} {home : Window.Home} {live : Window.Present}
    {s t : Virtual.Cpu home live} {known : Nat → Bool} {bytes : List UInt8}
    {am : AddrMode} {len count : Nat} (cc : BitVec 4),
    CondLoadCode cc bytes am len count → KnownCondition known cc →
    Kernel.Spec.Guarantees.Booted pin w e b →
    CoveredPrefix e sig b (j+1) →
    User (traceWith e sig b) j p →
    UserStep e sig (traceWith e sig b) p j →
    ((steppedWith e sig b j).cpu.Current_Event = .No_Event ∨
      (steppedWith e sig b j).cpu.Current_Event = .Interrupt_Event) →
    ExecClear (traceWith e sig b j).cpu →
    (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p →
    WindowMapped live p (traceWith e sig b j).cpu.external →
    @Harness.Spec.Controller.SlotReadyToStep guest _ _ s →
    Agree p known s (traceWith e sig b j) →
    CodeAt s bytes → DataLoadPre s.RIP (fun u => am.addr u (offsetBy s.RIP len)) count s →
    Kernel.Spec.Machine.stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1))

def condLoadForm {home : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  letI : Bindings := guest
  ∃ cc am len count, CondLoadCode cc bytes am len count ∧ KnownCondition known cc ∧
    DataLoadPre s.RIP (fun u => am.addr u (offsetBy s.RIP len)) count s ∧ next = known

def CondLoadTransport : Prop := SlotTransportFor condLoadForm

end Harness.Proofs.ProcessSlotTransport
