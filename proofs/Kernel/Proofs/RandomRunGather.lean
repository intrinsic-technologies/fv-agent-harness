import Kernel.Proofs.RandomRunMix
import Kernel.Proofs.RandomRunLoad

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip206b30 : Site 0x206b30 (Form.store32 1 (.base 5 (.d8 0x90))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b30 : Segment 0x206b30 0x206b33 1 :=
  Segment.spill ip206b30 0x123fe20 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206b33 : Site 0x206b33 (Form.load32 1 (.base 5 (.d8 0xc4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b33 : Segment 0x206b33 0x206b36 1 :=
  Segment.reg ip206b33 1 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b36 : Site 0x206b36 (Form.store32 1 (.base 5 (.d8 0x80))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b36 : Segment 0x206b36 0x206b39 1 :=
  Segment.spill ip206b36 0x123fe10 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206b39 : Site 0x206b39 (Form.store32X 0x44 5 (.base 5 (.d8 0xb0))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b39 : Segment 0x206b39 0x206b3d 1 :=
  Segment.spill ip206b39 0x123fe40 (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip206b3d : Site 0x206b3d (Form.store32X 0x44 0 (.base 5 (.d8 0xa0))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b3d : Segment 0x206b3d 0x206b41 1 :=
  Segment.spill ip206b3d 0x123fe30 (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip206b41 : Site 0x206b41 (Form.store32 6 (.base 5 (.d8 0x94))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b41 : Segment 0x206b41 0x206b44 1 :=
  Segment.spill ip206b41 0x123fe24 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206b44 : Site 0x206b44 (Form.load32 0 (.base 5 (.d8 0xc0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b44 : Segment 0x206b44 0x206b47 1 :=
  Segment.reg ip206b44 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b47 : Site 0x206b47 (Form.store32 0 (.base 5 (.d8 0x84))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b47 : Segment 0x206b47 0x206b4a 1 :=
  Segment.spill ip206b47 0x123fe14 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206b4a : Site 0x206b4a (Form.store32 7 (.base 5 (.d8 0xb4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b4a : Segment 0x206b4a 0x206b4d 1 :=
  Segment.spill ip206b4a 0x123fe44 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206b4d : Site 0x206b4d (Form.load32 0 (.base 5 (.d8 0xd4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b4d : Segment 0x206b4d 0x206b50 1 :=
  Segment.reg ip206b4d 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b50 : Site 0x206b50 (Form.store32 0 (.base 5 (.d8 0xa4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b50 : Segment 0x206b50 0x206b53 1 :=
  Segment.spill ip206b50 0x123fe34 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206b53 : Site 0x206b53 (Form.store32X 0x44 1 (.base 5 (.d8 0x98))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b53 : Segment 0x206b53 0x206b57 1 :=
  Segment.spill ip206b53 0x123fe28 (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip206b57 : Site 0x206b57 (Form.load32 0 (.base 5 (.d8 0xc8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b57 : Segment 0x206b57 0x206b5a 1 :=
  Segment.reg ip206b57 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b5a : Site 0x206b5a (Form.store32 0 (.base 5 (.d8 0x88))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b5a : Segment 0x206b5a 0x206b5d 1 :=
  Segment.spill ip206b5a 0x123fe18 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206b5d : Site 0x206b5d (Form.store32X 0x44 3 (.base 5 (.d8 0xb8))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b5d : Segment 0x206b5d 0x206b61 1 :=
  Segment.spill ip206b5d 0x123fe48 (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip206b61 : Site 0x206b61 (Form.load32 0 (.base 5 (.d8 0xcc))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b61 : Segment 0x206b61 0x206b64 1 :=
  Segment.reg ip206b61 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b64 : Site 0x206b64 (Form.store32 0 (.base 5 (.d8 0xa8))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b64 : Segment 0x206b64 0x206b67 1 :=
  Segment.spill ip206b64 0x123fe38 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206b67 : Site 0x206b67 (Form.store32X 0x44 6 (.base 5 (.d8 0x9c))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b67 : Segment 0x206b67 0x206b6b 1 :=
  Segment.spill ip206b67 0x123fe2c (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip206b6b : Site 0x206b6b (Form.load32 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b6b : Segment 0x206b6b 0x206b6e 1 :=
  Segment.reg ip206b6b 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206b6e : Site 0x206b6e (Form.store32 0 (.base 5 (.d8 0x8c))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b6e : Segment 0x206b6e 0x206b71 1 :=
  Segment.spill ip206b6e 0x123fe1c (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206b71 : Site 0x206b71 (Form.store32X 0x44 4 (.base 5 (.d8 0xbc))) :=
  ⟨Form.store32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b71 : Segment 0x206b71 0x206b75 1 :=
  Segment.spill ip206b71 0x123fe4c (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp])
    (by intro y q bp; direct_regs [load32X,Form.store32X]; rw [bp]; rfl)

theorem ip206b75 : Site 0x206b75 (Form.store32 2 (.base 5 (.d8 0xac))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206b75 : Segment 0x206b75 0x206b78 1 :=
  Segment.spill ip206b75 0x123fe3c (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem gather : Segment 0x206b30 0x206b78 22 :=
  (Segment.thenDo (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206b30
    mix206b33)
    (Segment.thenDo mix206b36
    (Segment.thenDo mix206b39
    mix206b3d)))
    (Segment.thenDo (Segment.thenDo mix206b41
    (Segment.thenDo mix206b44
    mix206b47))
    (Segment.thenDo mix206b4a
    (Segment.thenDo mix206b4d
    mix206b50))))
    (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206b53
    mix206b57)
    (Segment.thenDo mix206b5a
    (Segment.thenDo mix206b5d
    mix206b61)))
    (Segment.thenDo (Segment.thenDo mix206b64
    (Segment.thenDo mix206b67
    mix206b6b))
    (Segment.thenDo mix206b6e
    (Segment.thenDo mix206b71
    mix206b75)))))

end Kernel.Proofs.Direct.RandomRun
