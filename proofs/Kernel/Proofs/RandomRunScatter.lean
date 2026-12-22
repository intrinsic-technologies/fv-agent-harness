import Kernel.Proofs.RandomRunMix
import Kernel.Proofs.RandomRunLoad

namespace Kernel.Proofs.Direct.RandomRun
open X86Proofs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem ip206957 : Site 0x206957 (Form.load32 0 (.base 5 (.d8 0x80))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206957 : Segment 0x206957 0x20695a 1 :=
  Segment.reg ip206957 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip20695d : Site 0x20695d (Form.load32 0 (.base 5 (.d8 0x84))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix20695d : Segment 0x20695d 0x206960 1 :=
  Segment.reg ip20695d 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206960 : Site 0x206960 (Form.store32 0 (.base 5 (.d8 0xc0))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206960 : Segment 0x206960 0x206963 1 :=
  Segment.spill ip206960 0x123fe50 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206963 : Site 0x206963 (load32X 0x44 5 (.base 5 (.d8 0xb0))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206963 : Segment 0x206963 0x206967 1 :=
  Segment.reg ip206963 13 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206967 : Site 0x206967 (load32X 0x44 0 (.base 5 (.d8 0xa0))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206967 : Segment 0x206967 0x20696b 1 :=
  Segment.reg ip206967 8 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip20696b : Site 0x20696b (Form.load32 6 (.base 5 (.d8 0x94))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix20696b : Segment 0x20696b 0x20696e 1 :=
  Segment.reg ip20696b 6 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip20696e : Site 0x20696e (Form.load32 7 (.base 5 (.d8 0xb4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix20696e : Segment 0x20696e 0x206971 1 :=
  Segment.reg ip20696e 7 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206971 : Site 0x206971 (Form.load32 2 (.base 5 (.d8 0xa4))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206971 : Segment 0x206971 0x206974 1 :=
  Segment.reg ip206971 2 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206974 : Site 0x206974 (Form.store32 2 (.base 5 (.d8 0xd4))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206974 : Segment 0x206974 0x206977 1 :=
  Segment.spill ip206974 0x123fe64 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206977 : Site 0x206977 (load32X 0x44 1 (.base 5 (.d8 0x98))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206977 : Segment 0x206977 0x20697b 1 :=
  Segment.reg ip206977 9 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip20697b : Site 0x20697b (Form.load32 2 (.base 5 (.d8 0x88))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix20697b : Segment 0x20697b 0x20697e 1 :=
  Segment.reg ip20697b 2 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip20697e : Site 0x20697e (Form.store32 2 (.base 5 (.d8 0xc8))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix20697e : Segment 0x20697e 0x206981 1 :=
  Segment.spill ip20697e 0x123fe58 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206981 : Site 0x206981 (load32X 0x44 3 (.base 5 (.d8 0xb8))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206981 : Segment 0x206981 0x206985 1 :=
  Segment.reg ip206981 11 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206985 : Site 0x206985 (Form.load32 2 (.base 5 (.d8 0xa8))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206985 : Segment 0x206985 0x206988 1 :=
  Segment.reg ip206985 2 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206988 : Site 0x206988 (Form.store32 2 (.base 5 (.d8 0xcc))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206988 : Segment 0x206988 0x20698b 1 :=
  Segment.spill ip206988 0x123fe5c (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip20698b : Site 0x20698b (load32X 0x44 6 (.base 5 (.d8 0x9c))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix20698b : Segment 0x20698b 0x20698f 1 :=
  Segment.reg ip20698b 14 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip20698f : Site 0x20698f (Form.load32 0 (.base 5 (.d8 0x8c))) :=
  ⟨Form.load32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.load32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix20698f : Segment 0x20698f 0x206992 1 :=
  Segment.reg ip20698f 0 (by decide) (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem ip206992 : Site 0x206992 (Form.store32 0 (.base 5 (.d8 0xd0))) :=
  ⟨Form.store32_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    Form.store32_local _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206992 : Segment 0x206992 0x206995 1 :=
  Segment.spill ip206992 0x123fe60 (by decide)
    (by intro y bp; direct_normalize; direct_guard [bp])
    (by intro y q bp; direct_normalize; rw [bp]; rfl)

theorem ip206995 : Site 0x206995 (load32X 0x44 4 (.base 5 (.d8 0xbc))) :=
  ⟨load32X_ok _ _ _ (by unfold RexNoWPrefix; decide) (by unfold AddrMode.Valid; decide) rfl rfl,
    load32X_local _ _ _,by decide +kernel,by intro s t; rfl⟩

theorem mix206995 : Segment 0x206995 0x206999 1 :=
  Segment.reg ip206995 12 (by decide) (by decide)
    (by intro y bp; direct_regs [load32X,Form.store32X]; direct_guard [bp]) (fun _ _ => ⟨_,_,rfl⟩)

theorem scatter : Segment 0x206954 0x206999 21 :=
  (Segment.thenDo (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206954
    mix206957)
    (Segment.thenDo mix20695a
    (Segment.thenDo mix20695d
    mix206960)))
    (Segment.thenDo (Segment.thenDo mix206963
    mix206967)
    (Segment.thenDo mix20696b
    (Segment.thenDo mix20696e
    mix206971))))
    (Segment.thenDo (Segment.thenDo (Segment.thenDo mix206974
    mix206977)
    (Segment.thenDo mix20697b
    (Segment.thenDo mix20697e
    mix206981)))
    (Segment.thenDo (Segment.thenDo mix206985
    (Segment.thenDo mix206988
    mix20698b))
    (Segment.thenDo mix20698f
    (Segment.thenDo mix206992
    mix206995)))))

end Kernel.Proofs.Direct.RandomRun
