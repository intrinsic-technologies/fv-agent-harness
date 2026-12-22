import Kernel.Proofs.PrepMemoryMainFields

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {w : InitialWorld} {l : Loader} {x y : View} {m : Ram}

theorem ip20ae1b : PrepCert.Site 0x20ae1b (PrepCert.Form.load64 0x48 0 (.base 5 (.d8 0xc0))) :=
  ⟨PrepCert.Form.load64_ok _ _ _ (by unfold RexWPrefix; decide)
    (by unfold AddrMode.Valid; decide) rfl rfl,PrepCert.Form.load64_local _ _ _,
    by decide +kernel,by decide,⟨4,.load,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem ip20ae1f : PrepCert.Site 0x20ae1f (PrepCert.Form.store32 0 (.abs none 0 0x800014)) :=
  ⟨PrepCert.Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
   PrepCert.Form.store32_local _ _,by decide +kernel,by decide,
   ⟨7,.store,fun _ => false,rfl⟩,by prep_upper,by prep_df⟩

theorem header_run (h : RecordInput w x) (ip : y.pc = 0x20ae05)
    (sp : y.regs[4] = 0x123fef0) (bp : y.regs[5] = 0x123fff0)
    (ram : y.ram = wireRecords w x.ram) (bank : Bank y.ram) :
    PrepCert.Cert w l 5 y (RecordOutput w x) := by
  have stack : FinalStack w y.ram := by
    rw [ram]
    exact h.stack.meta ((descriptor_region w).outside _)
  refine writeField Legacy.at20ae05.site 0x20ae10 0x800000 12 ip bank
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b1 => ?_)
  refine writeField Legacy.at20ae10.site 0x20ae1b 0x800010 0x801000 rfl b1
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun b2 => ?_)
  have slot := ((stack.field (a := 0x800000) 12 (by decide)).field
    (a := 0x800010) 0x801000 (by decide)).count
  refine loadSlot ip20ae1b 0x20ae1f 0x123ffb0 _ rfl bp b2 rfl rfl
    (by decide) (by unfold inText; decide) slot ?_
  refine writeEax ip20ae1f 0x20ae26 0x800014 4 rfl b2
    rfl rfl (by decide) (by unfold inText; decide) ?_ (fun b3 => ?_)
  · change (y.put 0 (bump 4))[0].setWidth 32 = _
    rw [put_rax] <;> rfl
  refine writeField Legacy.at20ae26.site 0x20ae31 0x800018 0x802000 rfl b3
    (by decide) (by unfold inText; decide) id (fun _ => rfl) (fun _ => ?_)
  refine .done ⟨rfl,(put_rsp y _).trans sp,(put_rbp y _).trans bp,?_⟩
  exact congrArg header ram

end Kernel.Proofs.Direct.PrepMemory
