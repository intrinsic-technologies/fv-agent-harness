import Kernel.Proofs.RandomRunMix
import Kernel.Proofs.RandomRunLoad
import Kernel.Proofs.PrepMapRegs

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip206abe : Site 0x206abe (rol32X 0x41 0xc5 0x8) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206abe : Segment 0x206abe 0x206ac2 1 :=
  Segment.reg ip206abe 13 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ac2 : Site 0x206ac2 (PrepMap.add32X 0x44 0xea) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ac2 : Segment 0x206ac2 0x206ac5 1 :=
  Segment.reg ip206ac2 2 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ac8 : Site 0x206ac8 (rol32X 0x41 0xc1 0x7) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ac8 : Segment 0x206ac8 0x206acc 1 :=
  Segment.reg ip206ac8 9 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206acc : Site 0x206acc (PrepMap.add32X 0x44 0xf3) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206acc : Segment 0x206acc 0x206acf 1 :=
  Segment.reg ip206acc 3 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206acf : Site 0x206acf (Form.xor32 0xdf) :=
  ⟨Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206acf : Segment 0x206acf 0x206ad1 1 :=
  Segment.reg ip206acf 7 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ad1 : Site 0x206ad1 (rol32 0xc7 0x10) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ad1 : Segment 0x206ad1 0x206ad4 1 :=
  Segment.reg ip206ad1 7 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ad4 : Site 0x206ad4 (PrepMap.add32X 0x41 0xf8) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ad4 : Segment 0x206ad4 0x206ad7 1 :=
  Segment.reg ip206ad4 8 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ada : Site 0x206ada (rol32X 0x41 0xc6 0xc) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ada : Segment 0x206ada 0x206ade 1 :=
  Segment.reg ip206ada 14 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ade : Site 0x206ade (PrepMap.add32X 0x44 0xf3) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ade : Segment 0x206ade 0x206ae1 1 :=
  Segment.reg ip206ade 3 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ae1 : Site 0x206ae1 (Form.store32 3 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206ae1 : Segment 0x206ae1 0x206ae4 1 :=
  Segment.spill ip206ae1 0x123fe58 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206ae4 : Site 0x206ae4 (Form.xor32 0xdf) :=
  ⟨Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ae4 : Segment 0x206ae4 0x206ae6 1 :=
  Segment.reg ip206ae4 7 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ae6 : Site 0x206ae6 (rol32 0xc7 0x8) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ae6 : Segment 0x206ae6 0x206ae9 1 :=
  Segment.reg ip206ae6 7 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ae9 : Site 0x206ae9 (PrepMap.add32X 0x41 0xf8) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206ae9 : Segment 0x206ae9 0x206aec 1 :=
  Segment.reg ip206ae9 8 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206aef : Site 0x206aef (rol32X 0x41 0xc6 0x7) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206aef : Segment 0x206aef 0x206af3 1 :=
  Segment.reg ip206aef 14 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206af3 : Site 0x206af3 (PrepMap.add32 0xc8) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206af3 : Segment 0x206af3 0x206af5 1 :=
  Segment.reg ip206af3 0 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206af8 : Site 0x206af8 (rol32X 0x41 0xc3 0x10) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206af8 : Segment 0x206af8 0x206afc 1 :=
  Segment.reg ip206af8 11 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206afc : Site 0x206afc (load32X 0x44 2 (.base 5 (.d8 0xd4))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206afc : Segment 0x206afc 0x206b00 1 :=
  Segment.reg ip206afc 10 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b00 : Site 0x206b00 (PrepMap.add32X 0x45 0xda) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206b00 : Segment 0x206b00 0x206b03 1 :=
  Segment.reg ip206b00 10 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b06 : Site 0x206b06 (rol32 0xc1 0xc) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206b06 : Segment 0x206b06 0x206b09 1 :=
  Segment.reg ip206b06 1 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b09 : Site 0x206b09 (PrepMap.add32 0xc8) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206b09 : Segment 0x206b09 0x206b0b 1 :=
  Segment.reg ip206b09 0 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b0b : Site 0x206b0b (Form.store32 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b0b : Segment 0x206b0b 0x206b0e 1 :=
  Segment.spill ip206b0b 0x123fe60 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

end Kernel.Proofs.Direct.RandomRun
