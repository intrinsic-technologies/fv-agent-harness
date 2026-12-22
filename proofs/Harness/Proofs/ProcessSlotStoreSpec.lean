import Harness.Proofs.ProcessSlotCore
import Harness.Proofs.Window.Shape
import X86Proofs.Instructions.MovStore.Triple

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

abbrev slotSpace (p : Fin 16) (live : Window.Present) :=
  Window.view (Window.home (Window.large.1 p)) live

def SlotSpan : Prop :=
  ∀ {live : Window.Present} (p : Fin 16) {a : BitVec 64} {len : Nat},
    (∀ k < len, Window.IsMapped live (a.toNat + k)) →
    ∀ k < len, (slotSpace p live).vaToPa (a + BitVec.ofNat 64 k) =
      some (slotByte p (a.toNat + k))

def StoreStep : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {b : PlatformState} {j : Nat} {p : Fin 16}
    {s t : Virtual.Cpu home live} {known next : Nat → Bool}
    {u : Kernel.Proofs.Direct.BusCpu} {n : Nat} {a : BitVec 64} {v : BitVec n},
    Kernel.Proofs.Direct.BusStep e (steppedWith e sig b j) u →
    fixedPart u = fixedPart (input e (steppedWith e sig b j)) →
    Kernel.Proofs.Direct.IRQ.Quiet u →
    RegAgree next t u →
    t.external = memStore s.external a v →
    u.external.ram =
      (memStore (Kernel.Spec.Machine.View.mk (a := slotSpace p live)
        (steppedWith e sig b j).cpu.external) a v).ram →
    Kernel.Spec.Guarantees.Booted pin w e b →
    CoveredPrefix e sig b (j+1) →
    User (traceWith e sig b) j p →
    UserStep e sig (traceWith e sig b) p j →
    (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p →
    WindowMapped live p (traceWith e sig b j).cpu.external →
    Agree p known s (traceWith e sig b j) →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p next t (traceWith e sig b (j+1))

def RawStep : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} {w : InitialWorld} {e : PlatformEnv}
    {sig : SignalSchedule} {b : PlatformState} {j : Nat} {p : Fin 16}
    {s t : Virtual.Cpu home live} {known next : Nat → Bool}
    {u : Kernel.Proofs.Direct.BusCpu},
    Kernel.Proofs.Direct.BusStep e (steppedWith e sig b j) u →
    fixedPart u = fixedPart (input e (steppedWith e sig b j)) →
    Kernel.Proofs.Direct.IRQ.Quiet u →
    RegAgree next t u →
    t.external = s.external →
    u.external.ram = (steppedWith e sig b j).cpu.external →
    Kernel.Spec.Guarantees.Booted pin w e b →
    CoveredPrefix e sig b (j+1) →
    User (traceWith e sig b) j p →
    UserStep e sig (traceWith e sig b) p j →
    (traceWith e sig b j).cpu.CR3 = c6iMetalLayout.slotPml4 p →
    WindowMapped live p (traceWith e sig b j).cpu.external →
    Agree p known s (traceWith e sig b j) →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p next t (traceWith e sig b (j+1))

def PureStoreRegs : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} {known : Nat → Bool}
    {s t : Virtual.Cpu home live} {x u : Kernel.Proofs.Direct.BusCpu}
    {E : Effect} {a : BitVec 64} {len : Nat},
    RegAgree known s x →
    @Effect.Holds _ _ (Virtual.layout home live) E s t →
    E.components = [.mem a len, .rip] →
    u.RIP = E.rip → u.GPR = x.GPR → u.RFLAGS = x.RFLAGS →
    u.ZMM = x.ZMM → u.MXCSR = x.MXCSR → RegAgree known t u

def MovStoreStep : Prop :=
  ∀ {home : Window.Home} {live : Window.Present} [guest : Bindings]
    {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
    {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
    (rex : UInt8), RexWPrefix rex.toBitVec → ∀ (reg : BitVec 3) (am : AddrMode),
    am.Valid → rexX rex.toBitVec = am.rexX → rexB rex.toBitVec = am.rexB →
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
    CodeAt s (rex :: 0x89 :: am.modrm reg :: am.tail) →
    DataStorePre s.RIP (storeAddrAt s.RIP am (3 + am.tail.length)) 8 s →
    stepTo s t →
    User (traceWith e sig b) (j+1) p ∧ ExecClear (traceWith e sig b (j+1)).cpu ∧
    (traceWith e sig b (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
    WindowMapped live p (traceWith e sig b (j+1)).cpu.external ∧
    Agree p known t (traceWith e sig b (j+1))

end Harness.Proofs.ProcessSlotTransport
