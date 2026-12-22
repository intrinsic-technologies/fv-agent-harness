import Harness.Proofs.ProcessSlotCore
import X86Proofs.Instructions.Call.Triple

set_option autoImplicit false
namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

def CallRelStep : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (disp : BitVec 32),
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
    CodeAt s (encodeCallRel32 disp) →
    (branchTarget s.RIP 5 (disp.signExtend 64)).toNat < Virtual.ceiling →
    DataPushPre s.RIP s →
    stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1))

inductive IndirectCall {home : Window.Home} {live : Window.Present} [Bindings]
    (s : Virtual.Cpu home live) : List UInt8 → Prop where
  | reg (m : UInt8) (mode : modrmMod m = 3) (op : modrmReg m = 2)
      (pre : DataCallPre s.RIP
        (fun u => (Operand.reg (gprNumber 0 0 (modrmRm m)) : Operand 64).read u) s) :
      IndirectCall s [0xFF, m]
  | regRex (rex m : UInt8) (hr : RexPrefix rex.toBitVec)
      (mode : modrmMod m = 3) (op : modrmReg m = 2)
      (pre : DataCallPre s.RIP
        (fun u => (Operand.reg (gprNumber 0 (rexB rex.toBitVec) (modrmRm m)) : Operand 64).read u) s) :
      IndirectCall s [rex, 0xFF, m]
  | mem (am : AddrMode) (valid : am.Valid) (hx : am.rexX = 0) (hb : am.rexB = 0)
      (pre : DataCallMemPre s.RIP am s) : IndirectCall s (encodeCallM64 am)
  | memRex (rex : UInt8) (hr : RexPrefix rex.toBitVec) (am : AddrMode)
      (valid : am.Valid) (hx : rexX rex.toBitVec = am.rexX) (hb : rexB rex.toBitVec = am.rexB)
      (pre : DataCallMemRexPre s.RIP am s) : IndirectCall s (rex :: encodeCallM64 am)

def CallIndirectStep : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    {bytes : List UInt8},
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
    CodeAt s bytes → IndirectCall s bytes → stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1))

def callForm {home : Window.Home} {live : Window.Present} (guest _phys : Bindings)
    (known : Nat → Bool) (s : Virtual.Cpu home live) (bytes : List UInt8) (next : Nat → Bool) :
    Prop :=
  letI := guest
  next = known ∧ ((∃ disp, bytes = encodeCallRel32 disp ∧
    (branchTarget s.RIP 5 (disp.signExtend 64)).toNat < Virtual.ceiling ∧
    DataPushPre s.RIP s) ∨ IndirectCall s bytes)

end Harness.Proofs.ProcessSlotTransport
