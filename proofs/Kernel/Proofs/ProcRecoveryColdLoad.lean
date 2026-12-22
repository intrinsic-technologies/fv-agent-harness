import Kernel.Proofs.ProcRecoveryColdCopy
import Kernel.Proofs.ProcRecoveryLoadStartup

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Registry RoleLoader
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

elf_path ProcRecovery.Load.mapSegment
elf_path ProcRecovery.Load.copySegment
elf_path ProcRecovery.Load.one
elf_path ProcRecovery.Load.iterateRows
elf_path ProcRecovery.Load.bootPublic
elf_path ProcRecovery.Load.mapStackKept
elf_path ProcRecovery.Load.afterLoad

namespace Load
open Kernel.Proofs.Direct.ProcRecovery.Load
variable {w : InitialWorld} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {i : Fin 16} {r : Role} {s src info : Addr} {x y : View}

theorem boot (hw : valid w) (h : Caller i s src info x)
    (d : ProcRecovery.Source.Module w r src x.ram) :
    PC.High.Guard w D (journal i) (cost i x.ram info) x (BootPost i s info x) :=
  Cold.High.Load.bootPublic hw h d

variable [Kernel.Proofs.NetworkConfig]

theorem roleStackKept (hw : valid w) (h : RetainedElf w r x y)
    (log : ∀ p v, (c6iMetalLayout.slotRange r.slot).contains p → J p v) :
    PC.High.Guard w D J (cost r.slot y.ram 0x123ff50 + stackCost) y (KeptRole w r x y) := by
  obtain ⟨_,ready⟩ := h.ready
  have run : PC.High.Guard w D J (cost r.slot y.ram 0x123ff50) y
      (BootPost r.slot 0x123fef0 0x123ff50 y) :=
    (Cold.Load.boot (D := D) hw ready.caller ready.image).logMono
      (fun p v write => log p v (journal_slot write))
  refine (PC.High.Guard.present run ready.caller.present).bind ?_
  rintro z ⟨out,pres⟩
  have run := Cold.High.Load.afterLoad (D := D) (J := J) hw h out pres
    (.of_slot fun p => log p 0)
  exact run.weaken fun _ a => ⟨z,out,a⟩

end Load
end Kernel.Proofs.Direct.ProcRecovery.Cold
