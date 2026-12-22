import Harness.Proofs.WideMap
import Harness.Proofs.Startup.Entry

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24576
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Witness.Entry
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open Harness.Spec.Runtime Low
open scoped X86.Runtime.Syntax

abbrev base : Word := 0xbc0000000
abbrev path : Harness.Proofs.KernelSupport.Paging.Path := ⟨0x1c11027,0x1c12027,0x1c13027,0xbc0000067⟩

structure Tables (m : Ram) : Prop where
  root : EntryAt m 0x1c10000 path.pml4e
  directory : EntryAt m 0x1c11020 path.pdpte
  table : EntryAt m 0x1c12000 path.pde
  leaf : EntryAt m 0x1c13000 path.pte

structure Paging [b : Bindings] (s : Cpu) : Prop where
  active : c6iMetalLayout.activeSlotOfCR3 s.CR3 = some 0
  memory : Tables s.external.ram
  width : 46 ≤ b.processor.config.Max_Physical_Address ∧ b.processor.config.Max_Physical_Address ≤ 52
  smrr : Prelude.SMRRUnblocked b s
  cr4 : Prelude.SupportedIntegerCR4 s.CR4
  pks : s.CR4.PKS = 0
  cet : ∃ bit, Prelude.ReportsCPUFeature b.processor s CPUID_CET_SS_Encoding bit
  lme : s.IA32_EFER.LME = 1
  cache : ∃ mt, @Bindings.MemoryType.lookup _ b.processor b.memoryType b.cacheControl s base 0 = .ok mt

end JobChannel.HTTPS.Agent.Witness.Entry
