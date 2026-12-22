import Kernel.Proofs.RandomRunMix
import Kernel.Proofs.RandomRunLoad
import Kernel.Proofs.PrepMapRegs

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip2069b6 : Site 0x2069b6 (load32X 0x44 2 (.base 5 (.d8 0xc4))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix2069b6 : Segment 0x2069b6 0x2069ba 1 :=
  Segment.reg ip2069b6 10 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069ba : Site 0x2069ba (PrepMap.add32X 0x41 0xca) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069ba : Segment 0x2069ba 0x2069bd 1 :=
  Segment.reg ip2069ba 10 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069c4 : Site 0x2069c4 (PrepMap.add32X 0x45 0xe8) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069c4 : Segment 0x2069c4 0x2069c7 1 :=
  Segment.reg ip2069c4 8 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069ca : Site 0x2069ca (rol32 0xc1 0xc) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069ca : Segment 0x2069ca 0x2069cd 1 :=
  Segment.reg ip2069ca 1 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069cd : Site 0x2069cd (PrepMap.add32X 0x41 0xca) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069cd : Segment 0x2069cd 0x2069d0 1 :=
  Segment.reg ip2069cd 10 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069d3 : Site 0x2069d3 (rol32X 0x41 0xc5 0x8) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069d3 : Segment 0x2069d3 0x2069d7 1 :=
  Segment.reg ip2069d3 13 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069d7 : Site 0x2069d7 (PrepMap.add32X 0x45 0xe8) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069d7 : Segment 0x2069d7 0x2069da 1 :=
  Segment.reg ip2069d7 8 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069da : Site 0x2069da (Form.store32X 0x44 0 (.base 5 (.d32 0xffffff78))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix2069da : Segment 0x2069da 0x2069e1 1 :=
  Segment.spill ip2069da 0x123fe08 (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip2069e4 : Site 0x2069e4 (rol32 0xc1 0x7) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069e4 : Segment 0x2069e4 0x2069e7 1 :=
  Segment.reg ip2069e4 1 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069e7 : Site 0x2069e7 (load32X 0x44 0 (.base 5 (.d8 0xc0))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix2069e7 : Segment 0x2069e7 0x2069eb 1 :=
  Segment.reg ip2069e7 8 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069eb : Site 0x2069eb (PrepMap.add32X 0x41 0xf0) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069eb : Segment 0x2069eb 0x2069ee 1 :=
  Segment.reg ip2069eb 8 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069f1 : Site 0x2069f1 (rol32 0xc7 0x10) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069f1 : Segment 0x2069f1 0x2069f4 1 :=
  Segment.reg ip2069f1 7 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069f4 : Site 0x2069f4 (Form.load32 0 (.base 5 (.d8 0xd4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix2069f4 : Segment 0x2069f4 0x2069f7 1 :=
  Segment.reg ip2069f4 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069f7 : Site 0x2069f7 (PrepMap.add32 0xf8) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069f7 : Segment 0x2069f7 0x2069f9 1 :=
  Segment.reg ip2069f7 0 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069f9 : Site 0x2069f9 (Form.xor32 0xc6) :=
  ⟨Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069f9 : Segment 0x2069f9 0x2069fb 1 :=
  Segment.reg ip2069f9 6 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069fb : Site 0x2069fb (rol32 0xc6 0xc) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069fb : Segment 0x2069fb 0x2069fe 1 :=
  Segment.reg ip2069fb 6 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip2069fe : Site 0x2069fe (PrepMap.add32X 0x41 0xf0) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix2069fe : Segment 0x2069fe 0x206a01 1 :=
  Segment.reg ip2069fe 8 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a04 : Site 0x206a04 (rol32 0xc7 0x8) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a04 : Segment 0x206a04 0x206a07 1 :=
  Segment.reg ip206a04 7 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a07 : Site 0x206a07 (PrepMap.add32 0xf8) :=
  ⟨PrepMap.add32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a07 : Segment 0x206a07 0x206a09 1 :=
  Segment.reg ip206a07 0 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

end Kernel.Proofs.Direct.RandomRun
