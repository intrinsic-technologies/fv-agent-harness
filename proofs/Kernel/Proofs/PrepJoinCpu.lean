import Kernel.Proofs.PrepJoinFixed
import Kernel.Proofs.PairBoot
import Kernel.Proofs.BootPairReset

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {m : Ram} {s : GrubBoot.State}
variable {source tail : PlatformEnv} {model : PlatformState}

def registers (len : Nat) : Vector Addr 32 :=
  let zero := Vector.replicate 32 (0#64)
  (zero.set! 4 (0x123fff8#64)).set! 7 (BitVec.ofNat 64 len)

structure Arrived (w : InitialWorld) (s : GrubBoot.State) : Prop where
  fixed : Fixed s.cpu
  rip : s.cpu.RIP = 0x208000
  next : s.cpu.Next_IP = 0x20039c
  call : s.cpu.Branch_Taken = true
  regs : s.cpu.GPR = registers (bootSecretKeyLen w)
  flags : s.cpu.RFLAGS = 2
  event : s.cpu.Current_Event = .No_Event ∨ s.cpu.Current_Event = .Interrupt_Event

theorem Arrived.cpu (h : Arrived w s) (shift : Suffix source tail s)
    (boot : Booted pin (entryWorld w m s) tail model) :
    s.cpu = {model.cpu with traceEventsRev := s.cpu.traceEventsRev, external := s.cpu.external} := by
  obtain ⟨d,hd,_⟩ := (entry boot).memory
  rw [boot_entry_eq boot hd]
  refine h.fixed.agree (stable_entry boot.1 tail (installed (entryWorld w m s) tail d.ram) d.nic)
    rfl h.rip h.next h.call ?_ h.flags ?_ ?_ ?_
  · change s.cpu.GPR = ((Vector.replicate 32 (0#64)).set! 4
      (kernelStackTop (entryWorld w m s).layout - 8#64)).set! 7
        (BitVec.ofNat 64 (bootSecretKeyLen w))
    rw [boot.1.1.layoutIsC6iMetal]
    exact h.regs
  · change s.cpu.Current_Event =
      if s.cpu.Current_Event == .Interrupt_Event then .Interrupt_Event else .No_Event
    rcases h.event with no | irq
    · rw [no]
      rfl
    · rw [irq]
      rfl
  · change s.cpu.Interrupt_Vector = ((s.cpu.Interrupt_Vector.toNat % 256 : Nat) : Int)
    have := h.fixed.vector
    omega
  · exact ((suffix_iff_pointwise _ _ _).mp shift).2.1.symm

theorem Arrived.relation (h : Arrived w s) (shift : Suffix source tail s)
    (boot : Booted pin (entryWorld w m s) tail model) {dev : BootNic}
    (reset : bootNic c6iMetalLayout w.deviceMac w.nicMmioBase s.cpu.external = some dev)
    (mem : AgreeOn (fun p => DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ MmioMemory w p)
      s.cpu.external model.cpu.external) :
    BootPair.Rel (entryWorld w m s) s dev.ram (BootPair.actual source s dev) model :=
  BootPair.Rel.initial shift boot reset (h.cpu shift boot)
    ((BootPair.memory_iff boot reset).mpr mem)

end Kernel.Proofs.Direct.PrepJoin
