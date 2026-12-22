import Kernel.Proofs.RandomRunMix
import Kernel.Proofs.RandomRunLoad
import Kernel.Proofs.PrepMapRegs

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip206a09 : Site 0x206a09 (Form.store32 0 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206a09 : Segment 0x206a09 0x206a0c 1 :=
  Segment.spill ip206a09 0x123fe64 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206a0c : Site 0x206a0c (Form.xor32 0xc6) :=
  ⟨Form.xor32_ok _ rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a0c : Segment 0x206a0c 0x206a0e 1 :=
  Segment.reg ip206a0c 6 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a0e : Site 0x206a0e (rol32 0xc6 0x7) :=
  ⟨rol32_ok _ _ rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a0e : Segment 0x206a0e 0x206a11 1 :=
  Segment.reg ip206a0e 6 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a11 : Site 0x206a11 (Form.load32 3 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206a11 : Segment 0x206a11 0x206a14 1 :=
  Segment.reg ip206a11 3 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a14 : Site 0x206a14 (PrepMap.add32X 0x44 0xcb) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a14 : Segment 0x206a14 0x206a17 1 :=
  Segment.reg ip206a14 3 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a1a : Site 0x206a1a (rol32X 0x41 0xc3 0x10) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a1a : Segment 0x206a1a 0x206a1e 1 :=
  Segment.reg ip206a1a 11 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a1e : Site 0x206a1e (load32X 0x44 7 (.base 5 (.d8 0xcc))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206a1e : Segment 0x206a1e 0x206a22 1 :=
  Segment.reg ip206a1e 15 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a22 : Site 0x206a22 (PrepMap.add32X 0x45 0xdf) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a22 : Segment 0x206a22 0x206a25 1 :=
  Segment.reg ip206a22 15 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a28 : Site 0x206a28 (rol32X 0x41 0xc1 0xc) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a28 : Segment 0x206a28 0x206a2c 1 :=
  Segment.reg ip206a28 9 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a2c : Site 0x206a2c (PrepMap.add32X 0x44 0xcb) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a2c : Segment 0x206a2c 0x206a2f 1 :=
  Segment.reg ip206a2c 3 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a32 : Site 0x206a32 (rol32X 0x41 0xc3 0x8) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a32 : Segment 0x206a32 0x206a36 1 :=
  Segment.reg ip206a32 11 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a36 : Site 0x206a36 (PrepMap.add32X 0x45 0xdf) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a36 : Segment 0x206a36 0x206a39 1 :=
  Segment.reg ip206a36 15 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a3c : Site 0x206a3c (rol32X 0x41 0xc1 0x7) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a3c : Segment 0x206a3c 0x206a40 1 :=
  Segment.reg ip206a3c 9 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a40 : Site 0x206a40 (Form.load32 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206a40 : Segment 0x206a40 0x206a43 1 :=
  Segment.reg ip206a40 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a43 : Site 0x206a43 (PrepMap.add32X 0x44 0xf0) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a43 : Segment 0x206a43 0x206a46 1 :=
  Segment.reg ip206a43 0 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a49 : Site 0x206a49 (rol32X 0x41 0xc4 0x10) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a49 : Segment 0x206a49 0x206a4d 1 :=
  Segment.reg ip206a49 12 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a4d : Site 0x206a4d (PrepMap.add32X 0x44 0xe2) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a4d : Segment 0x206a4d 0x206a50 1 :=
  Segment.reg ip206a4d 2 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a53 : Site 0x206a53 (rol32X 0x41 0xc6 0xc) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a53 : Segment 0x206a53 0x206a57 1 :=
  Segment.reg ip206a53 14 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a57 : Site 0x206a57 (PrepMap.add32X 0x44 0xf0) :=
  ⟨PrepMap.add32X_ok _ _ (by unfold RexNoWPrefix; decide) rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a57 : Segment 0x206a57 0x206a5a 1 :=
  Segment.reg ip206a57 0 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206a5d : Site 0x206a5d (rol32X 0x41 0xc4 0x8) :=
  ⟨rol32X_ok _ _ _ (by unfold RexNoWPrefix; decide) rfl rfl,
    Form.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by decide +kernel,by intro s t; rfl⟩

theorem mix206a5d : Segment 0x206a5d 0x206a61 1 :=
  Segment.reg ip206a5d 12 (by decide) (by decide)
    (fun _ _ => trivial) (fun _ _ => ⟨_,_,rfl⟩)

end Kernel.Proofs.Direct.RandomRun
