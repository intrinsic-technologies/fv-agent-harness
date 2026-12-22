import Harness.Proofs.ProcessSlotEffect
import Harness.Proofs.ProcessSlotNext
import Harness.Proofs.Virtual.Fetch
import Kernel.Proofs.UserStepBusFetch

set_option autoImplicit false

namespace Harness.Proofs.ProcessSlotTransport
open X86 X86.Machine X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.PageTable
open JobChannel.Startup

theorem cells_kept {σ : Type} [PhysicalMemory σ] [MemoryLayout σ] {e : Effect}
    {s s' : X86.State σ} (noMem : ∀ w ∈ e.writes, w.component.isMem = false)
    (h : e.Holds s s') (cell : MemoryLayout.Cell (σ := σ)) :
    MemoryLayout.cellByte s'.external cell = MemoryLayout.cellByte s.external cell := by
  apply h.agrees.memory cell
  intro c hc touch
  have nm : c.isMem = false := by
    unfold Effect.components at hc
    rcases List.mem_append.mp hc with hc | hc
    · rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
        exact noMem w hw
      · split at hc <;> simp at hc
        subst hc
        rfl
    · simp at hc
      subst hc
      rfl
  have cov : c.Covers = fun _ => False := by
    funext x
    cases c <;> first | rfl | simp [Component.isMem] at nm
  rw [cov] at touch
  exact MemoryLayout.touches_empty touch

def busOf (c : X86.State Ram) (st : UInt8) : X86.State Uart.Bus :=
  { c with external := { ram := c.external, status := st } }

theorem RegAgree.bus {σ : Type} {known : Nat → Bool} {s : X86.State σ} {c : X86.State Ram}
    (h : RegAgree known s c) (st : UInt8) : RegAgree known s (busOf c st) :=
  ⟨h.rip,h.gpr,h.flags,h.xmm,h.mxcsr⟩

theorem RegAgree.unbus {σ : Type} {known : Nat → Bool} {s : X86.State σ} {u : X86.State Uart.Bus}
    {c : X86.State Ram} (h : RegAgree known s u)
    (eq : ({u with external := c.external} : X86.State Ram) = c) : RegAgree known s c := by
  rw [← eq]
  exact ⟨h.rip,h.gpr,h.flags,h.xmm,h.mxcsr⟩

variable {home : Window.Home} {live : Window.Present}

theorem Agree.next {p : Fin 16} {known : Nat → Bool} {E : Effect}
    {s t : Virtual.Cpu home live} {x x' : PlatformState} {st : UInt8} {u : X86.State Uart.Bus}
    (simple : ∀ w ∈ E.writes, SimpleWrite w)
    (noMem : ∀ w ∈ E.writes, w.component.isMem = false)
    (pre : Agree p known s x)
    (mapped : WindowMapped live p x.cpu.external)
    (guest : @Effect.Holds _ _ (Virtual.layout home live) E s t)
    (bus : @Effect.Holds _ _ (Kernel.Proofs.Direct.UserStepBus.userLayout live p) E
      (busOf x.cpu st) u)
    (next : ({u with external := x'.cpu.external} : X86.State Ram) = x'.cpu)
    (slot : ∀ q, (c6iMetalLayout.slotRange p).contains q →
      PhysicalMemory.read x'.cpu.external q = PhysicalMemory.read u.external.ram q) :
    Agree p (after known E) t x' := by
  letI := Virtual.layout home live
  letI := Kernel.Proofs.Direct.UserStepBus.userLayout live p
  refine ⟨(RegAgree.effect simple (pre.regs.bus st) guest bus).unbus next,?_⟩
  intro v hv
  have gcell := cells_kept noMem guest
  have bcell := cells_kept noMem bus
  have inslot := userByteAddress_in_slot (mapped v hv)
  rw [slot _ inslot]
  have hb := bcell (slotByte p v)
  change PhysicalMemory.read u.external.ram (slotByte p v) =
    PhysicalMemory.read x.cpu.external (slotByte p v) at hb
  rw [hb,← pre.bytes v hv]
  show ((Window.view home live).vaToPa (BitVec.ofNat 64 v)).bind (fun pa => t.external.ram[pa]?) =
    ((Window.view home live).vaToPa (BitVec.ofNat 64 v)).bind (fun pa => s.external.ram[pa]?)
  cases (Window.view home live).vaToPa (BitVec.ofNat 64 v) with
  | none => rfl
  | some pa => exact gcell pa

end Harness.Proofs.ProcessSlotTransport
