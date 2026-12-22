import Kernel.Proofs.RandomRunMix
import Kernel.Proofs.RandomRunLoad
import Kernel.Proofs.PrepMapRegs

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip206a61 : Site 0x206a61 (PrepMap.add32X 0x44 0xe2) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a61 : Segment 0x206a61 0x206a64 1 :=
  Segment.reg ip206a61 2 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a67 : Site 0x206a67 (rol32X 0x41 0xc6 0x7) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a67 : Segment 0x206a67 0x206a6b 1 :=
  Segment.reg ip206a67 14 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a6b : Site 0x206a6b (PrepMap.add32X 0x41 0xf2) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a6b : Segment 0x206a6b 0x206a6e 1 :=
  Segment.reg ip206a6b 10 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a71 : Site 0x206a71 (rol32X 0x41 0xc4 0x10) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a71 : Segment 0x206a71 0x206a75 1 :=
  Segment.reg ip206a71 12 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a75 : Site 0x206a75 (PrepMap.add32X 0x45 0xe7) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a75 : Segment 0x206a75 0x206a78 1 :=
  Segment.reg ip206a75 15 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a7b : Site 0x206a7b (rol32 0xc6 0xc) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a7b : Segment 0x206a7b 0x206a7e 1 :=
  Segment.reg ip206a7b 6 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a7e : Site 0x206a7e (PrepMap.add32X 0x41 0xf2) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a7e : Segment 0x206a7e 0x206a81 1 :=
  Segment.reg ip206a7e 10 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a81 : Site 0x206a81 (Form.store32X 0x44 2 (.base 5 (.d8 0xc4))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206a81 : Segment 0x206a81 0x206a85 1 :=
  Segment.spill ip206a81 0x123fe54 (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip206a88 : Site 0x206a88 (rol32X 0x41 0xc4 0x8) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a88 : Segment 0x206a88 0x206a8c 1 :=
  Segment.reg ip206a88 12 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a8c : Site 0x206a8c (PrepMap.add32X 0x45 0xe7) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a8c : Segment 0x206a8c 0x206a8f 1 :=
  Segment.reg ip206a8c 15 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a8f : Site 0x206a8f (Form.store32X 0x44 7 (.base 5 (.d8 0xcc))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206a8f : Segment 0x206a8f 0x206a93 1 :=
  Segment.spill ip206a8f 0x123fe5c (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip206a96 : Site 0x206a96 (rol32 0xc6 0x7) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a96 : Segment 0x206a96 0x206a99 1 :=
  Segment.reg ip206a96 6 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a99 : Site 0x206a99 (PrepMap.add32X 0x45 0xc8) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a99 : Segment 0x206a99 0x206a9c 1 :=
  Segment.reg ip206a99 8 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a9f : Site 0x206a9f (rol32X 0x41 0xc5 0x10) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a9f : Segment 0x206a9f 0x206aa3 1 :=
  Segment.reg ip206a9f 13 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206aa3 : Site 0x206aa3 (PrepMap.add32X 0x44 0xea) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206aa3 : Segment 0x206aa3 0x206aa6 1 :=
  Segment.reg ip206aa3 2 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206aa9 : Site 0x206aa9 (rol32X 0x41 0xc1 0xc) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206aa9 : Segment 0x206aa9 0x206aad 1 :=
  Segment.reg ip206aa9 9 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206aad : Site 0x206aad (PrepMap.add32X 0x45 0xc8) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206aad : Segment 0x206aad 0x206ab0 1 :=
  Segment.reg ip206aad 8 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206ab0 : Site 0x206ab0 (Form.store32X 0x44 0 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206ab0 : Segment 0x206ab0 0x206ab4 1 :=
  Segment.spill ip206ab0 0x123fe50 (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip206ab7 : Site 0x206ab7 (load32X 0x44 0 (.base 5 (.d32 0xffffff78))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206ab7 : Segment 0x206ab7 0x206abe 1 :=
  Segment.reg ip206ab7 8 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

end Kernel.Proofs.Direct.RandomRun
