import Kernel.Proofs.PrepJoinRanges
import Kernel.Proofs.PrepTablesCompare

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepJoin
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e tail : PlatformEnv} {l : Loader} {hw : Hardware}
variable {cpu : RamState} {s : GrubBoot.State} {model : PlatformState} {dev : BootNic}

theorem Entry.descriptors (h : Entry w e l hw cpu.external s) (long : LongEntry pin l e cpu)
    (boot : Booted pin (entryWorld w cpu.external s) tail model) :
    Frame (DescriptorTables c6iMetalLayout).contains model.cpu.external s.cpu.external := by
  intro p hp
  change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1204069 at hp
  by_cases gdt : p.toNat < 0x1201000
  · exact PrepTables.gdt_frame long h.tables.gdt boot p ⟨hp.1,gdt⟩
  obtain ⟨m,image⟩ := PrepTables.model_tables boot
  have atP := image p (by unfold Descriptors.Area; omega)
  by_cases idt : p.toNat < 0x1202000
  · exact (h.tables.idt m p ⟨by omega,idt⟩).trans atP.symm
  exact (h.tables.tss m p ⟨by omega,hp.2⟩).trans atP.symm

theorem Entry.memory (h : Entry w e l hw cpu.external s) (i : PrepPlan.Inputs w e l hw cpu)
    (suffix : Suffix e tail s) (boot : Booted pin (entryWorld w cpu.external s) tail model) :
    AgreeOn (fun p => DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ MmioMemory w p)
      s.cpu.external model.cpu.external := by
  rintro p ⟨decl,ram⟩
  by_cases tables : (DescriptorTables c6iMetalLayout).contains p
  · exact h.descriptors i.long boot p tables
  · exact h.outsideDescriptors i suffix boot p ⟨decl,ram,tables⟩

theorem Entry.initial (h : Entry w e l hw cpu.external s) (i : PrepPlan.Inputs w e l hw cpu)
    (suffix : Suffix e tail s) (boot : Booted pin (entryWorld w cpu.external s) tail model)
    (device : bootNic c6iMetalLayout w.deviceMac w.nicMmioBase s.cpu.external = some dev) :
    BootPair.Rel (entryWorld w cpu.external s) s dev.ram (BootPair.actual e s dev) model :=
  h.arrived.relation suffix boot device (h.memory i suffix boot)

theorem Entry.boot (h : Entry w e l hw cpu.external s) (i : PrepPlan.Inputs w e l hw cpu) :
    ∃ tail model dev, Suffix e tail s ∧ Booted pin (entryWorld w cpu.external s) tail model ∧
      bootNic c6iMetalLayout w.deviceMac w.nicMmioBase s.cpu.external = some dev ∧
      BootPair.Rel (entryWorld w cpu.external s) s dev.ram (BootPair.actual e s dev) model := by
  let tail := e.shift s.index s.cpu.oracle
  have suffix : Suffix e tail s := rfl
  have world := BootPair.valid_entryWorld i.configuredWorld cpu.external s
  obtain ⟨model,init,_⟩ := boot_exists (w := entryWorld w cpu.external s) world tail
  obtain ⟨dev,device⟩ := BootPair.boot_device_exists i.world s
  have boot : Booted pin (entryWorld w cpu.external s) tail model :=
    ⟨world,BootPair.valid_tail suffix i.env,init⟩
  exact ⟨tail,model,dev,suffix,boot,device,h.initial i suffix boot device⟩

end Kernel.Proofs.Direct.PrepJoin
