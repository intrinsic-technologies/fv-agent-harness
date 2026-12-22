import Kernel.Proofs.ResumePlan
import Kernel.Proofs.Security

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Resume
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Proofs.Checked.Execution
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

universe u
variable {A : Type u} {e : PlatformEnv} {sig : SignalSchedule} {P : Check}
variable {i n : Nat} {b c d b₀ : PlatformState} {a : A}
variable {w : InitialWorld} {o r : StepObs} {I : Invariant}
variable {Inv : Assertion A} {G : Gate} {Next : A → A → Prop} {Done : A → Prop}

theorem boot_no_pending (hb : Booted pin w e b) : ¬ Pending b := by
  have boot := hb.2.2
  rw [boot_unfold,entry_decompose] at boot
  obtain ⟨d,hd,_,_,_⟩ := boot_device (w := w) hb.1 (handoffRam w)
  rw [hd,Option.bind_some] at boot
  cases hl : Kernel.Spec.Elf.loadElf64 pin.kernelBytes w.layout.kernelCode d.ram with
  | none =>
    rw [hl] at boot
    contradiction
  | some pair =>
    rw [hl,Option.map_some] at boot
    have eq := Option.some.inj boot
    subst b
    change ¬ ((if w.bootHandoff.interruptPending then
      X86.Helpers.Asynchronous_Event_Type.Interrupt_Event else .No_Event) = .NMI_Event)
    split <;> decide

theorem boot_budget (hb : Booted pin w e b) :
    budget sig n 0 b = arrivals sig n := by
  have clear := boot_no_pending hb
  unfold Pending at clear
  rw [budget,pendingBit,ite_eq_right clear,arrivals,Nat.sub_zero,Nat.add_zero]

def SlotZero : Post := fun _ b =>
  b.cpu.CPL = 3 ∧ Kernel.Spec.Layout.c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3 = some 0

def UserOrIdle : Post := fun _ b =>
  (b.cpu.CPL = 3 ∧ (Kernel.Spec.Layout.c6iMetalLayout.activeSlotOfCR3 b.cpu.CR3).isSome) ∨
  (b.cpu.CPL = 0 ∧ b.cpu.RIP = Kernel.Spec.PinnedKernel.pinnedKernel.idlePollRip)

end Kernel.Proofs.Direct.Resume
