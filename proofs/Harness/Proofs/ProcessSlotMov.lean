import Harness.Proofs.ProcessSlotGlue
import Harness.Proofs.SpecBridge.Controller
import Kernel.Proofs.ProcessFetchReady
import Kernel.Proofs.UserStepBusArmedNext
import Kernel.Proofs.ProcessUserTables

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input bindAt)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual

theorem ExecClear.raise {c : PlatformState} (h : ExecClear c.cpu) (o : Option AsyncSignal) :
    ExecClear (raiseSignal o c).cpu := by
  rcases o with _ | (_ | _) <;> exact ⟨h.movss,h.singleStep,h.tf,h.rf,h.repeatClear⟩

theorem raise_external (o : Option AsyncSignal) (c : PlatformState) :
    (raiseSignal o c).cpu.external = c.cpu.external := by
  rcases o with _ | (_ | _) <;> rfl

theorem raise_CPL (o : Option AsyncSignal) (c : PlatformState) :
    (raiseSignal o c).cpu.CPL = c.cpu.CPL := by
  rcases o with _ | (_ | _) <;> rfl

theorem raise_CR3 (o : Option AsyncSignal) (c : PlatformState) :
    (raiseSignal o c).cpu.CR3 = c.cpu.CR3 := by
  rcases o with _ | (_ | _) <;> rfl

theorem Agree.raise {home : Window.Home} {live : Window.Present} {p : Fin 16}
    {known : Nat → Bool} {s : Virtual.Cpu home live} {c : PlatformState}
    (h : Agree p known s c) (o : Option AsyncSignal) : Agree p known s (raiseSignal o c) := by
  have r := h.regs
  refine ⟨?_,?_⟩
  · rcases o with _ | (_ | _) <;> exact ⟨r.rip,r.gpr,r.flags,r.xmm,r.mxcsr⟩
  · intro v hv
    rw [raise_external]
    exact h.bytes v hv

variable {home : Window.Home} {live : Window.Present}

theorem codeIn_bus {p : Fin 16} {known : Nat → Bool} {s : Virtual.Cpu home live}
    {x : PlatformState} {st : UInt8} {bytes : List UInt8}
    (pre : Agree p known s x) (code : CodeAt s bytes) :
    @CodeIn Uart.Bus _ (Kernel.Proofs.Direct.UserStepBus.userLayout live p)
      (codeRange s.RIP bytes) (busOf x.cpu st) := by
  intro y hy
  obtain ⟨⟨i,hi⟩,rfl⟩ := (mem_codeRange_iff _ _ _).mp hy
  have hr := code i hi
  change ((Window.view home live).vaToPa (offsetBy s.RIP i)).bind
    (fun pa => s.external.ram[pa]?) = some bytes[i] at hr
  cases hv : (Window.view home live).vaToPa (offsetBy s.RIP i) with
  | none => rw [hv] at hr; cases hr
  | some pa =>
    obtain ⟨mapped,_⟩ := Window.translates.mp hv
    refine ⟨?_,mapped,?_⟩
    · have := mapped.2.1
      change (offsetBy s.RIP i).toNat < 2^64 - 2^32
      unfold Window.startVA Window.extent at this
      omega
    · have eq := pre.bytes _ mapped
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at eq
      change PhysicalMemory.read x.cpu.external (slotByte p (offsetBy s.RIP i).toNat) = _
      rw [← eq]
      exact hr

theorem codeIn_guest {s : Virtual.Cpu home live} {bytes : List UInt8} (code : CodeAt s bytes) :
    @CodeIn _ _ (Virtual.layout home live) (codeRange s.RIP bytes) s := by
  intro y hy
  obtain ⟨⟨i,hi⟩,rfl⟩ := (mem_codeRange_iff _ _ _).mp hy
  have hr := code i hi
  refine ⟨?_,hr⟩
  change ((Window.view home live).vaToPa (offsetBy s.RIP i)).bind
    (fun pa => s.external.ram[pa]?) = some bytes[i] at hr
  cases hv : (Window.view home live).vaToPa (offsetBy s.RIP i) with
  | none => rw [hv] at hr; cases hr
  | some pa =>
    obtain ⟨mapped,_⟩ := Window.translates.mp hv
    have := mapped.2.1
    change (offsetBy s.RIP i).toNat < Virtual.ceiling
    exact this

end Harness.Proofs.ProcessSlotTransport
