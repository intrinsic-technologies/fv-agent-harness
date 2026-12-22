import Harness.Proofs.FamilyChoice
import Kernel.Spec.Guarantees.ProcessView.Images
import Harness.Spec.KernelRun
import Harness.Spec.Controller.Slot

set_option autoImplicit false

noncomputable section

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Kernel.Spec.PageTable Kernel.Spec.Machine Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

def slotByte (p : Fin 16) (v : Nat) : BitVec 64 :=
  c6iMetalLayout.slotBase p + BitVec.ofNat 64 (v - Window.startVA)

def WindowMapped (live : Window.Present) (p : Fin 16) (m : Ram) : Prop :=
  ∀ v, Window.IsMapped live v → userByteAddress m p v true (slotByte p v)

def flagBits : List Nat := [0, 2, 4, 6, 7, 10, 11]

def Tracked (known : Nat → Bool) (i : Nat) : Prop := i ∈ flagBits ∧ known i = true

structure RegAgree {σ τ : Type} (known : Nat → Bool) (s : X86.State σ) (u : X86.State τ) :
    Prop where
  rip : s.RIP = u.RIP
  gpr : ∀ g : Fin 16, s.GPR[g.val]'(by omega) = u.GPR[g.val]'(by omega)
  flags : ∀ i, Tracked known i → BitVec.getLsbD s.RFLAGS i = BitVec.getLsbD u.RFLAGS i
  xmm : ∀ g : Fin 16,
    (s.ZMM[g.val]'(by omega)).setWidth 128 = (u.ZMM[g.val]'(by omega)).setWidth 128
  mxcsr : s.MXCSR = u.MXCSR

structure Agree {home : Window.Home} {live : Window.Present} (p : Fin 16) (known : Nat → Bool)
    (s : Virtual.Cpu home live) (x : PlatformState) : Prop where
  regs : RegAgree known s x.cpu
  bytes : ∀ v, Window.IsMapped live v →
    PhysicalMemory.read s.external (BitVec.ofNat 64 v) =
      PhysicalMemory.read x.cpu.external (slotByte p v)

structure ExecClear (c : X86.State Ram) : Prop where
  movss : c.Event_Blocked.MOVSS_BLOCKING = false
  singleStep : c.Debug_Single_Step_Trap_Detected = false
  tf : Prelude.RFLAGS.TrapFlagClear c.RFLAGS
  rf : Prelude.RFLAGS.ResumeFlagClear c.RFLAGS
  repeatClear : c.Repeat_String_Operation = false

def offsetBy (a : BitVec 64) (i : Nat) : BitVec 64 := a + BitVec.ofNat 64 i

def CodeAt {home : Window.Home} {live : Window.Present} (s : Virtual.Cpu home live)
    (bytes : List UInt8) : Prop :=
  ∀ i (h : i < bytes.length),
    PhysicalMemory.read s.external (offsetBy s.RIP i) = some bytes[i]

def SlotTransportFor
    (forms : ∀ {home : Window.Home} {live : Window.Present}, (guest phys : Bindings) →
      (known : Nat → Bool) → Virtual.Cpu home live → List UInt8 → (next : Nat → Bool) → Prop) :
    Prop :=
  ∀ (guest : Bindings) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat)
    (p : Fin 16) (home : Window.Home) (live : Window.Present),
    Kernel.Spec.Guarantees.Booted Harness.Spec.Runtime.large w e b →
    let tr := traceWith e sig b
    let x := steppedWith e sig b j
    ∀ (s t : Virtual.Cpu home live) (bytes : List UInt8) (known next : Nat → Bool),
      CoveredPrefix e sig b (j+1) →
      User tr j p →
      UserStep e sig tr p j →
      (x.cpu.Current_Event = .No_Event ∨ x.cpu.Current_Event = .Interrupt_Event) →
      Kernel.Spec.Guarantees.interruptFlag x.cpu = 0#1 →
      ExecClear (tr j).cpu →
      (tr j).cpu.CR3 = c6iMetalLayout.slotPml4 p →
      WindowMapped live p (tr j).cpu.external →
      @Harness.Spec.Controller.SlotReadyToStep guest _ _ s →
      Agree p known s (tr j) →
      forms guest (mkStepBindings e.staticBindings x.tsc) known s bytes next → CodeAt s bytes →
      @stepTo _ _ guest (@Virtual.walk home live guest) (@Virtual.delivery home live guest) s t →
      @Harness.Spec.Controller.SlotReadyToStep guest _ _ t →
      User tr (j+1) p ∧ ExecClear (tr (j+1)).cpu ∧ (tr (j+1)).cpu.CR3 = c6iMetalLayout.slotPml4 p ∧
        WindowMapped live p (tr (j+1)).cpu.external ∧ Agree p next t (tr (j+1))

end Harness.Proofs.ProcessSlotTransport
