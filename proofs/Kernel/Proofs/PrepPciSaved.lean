import Kernel.Proofs.PrepPciStack
import Kernel.Proofs.Loop

namespace Kernel.Proofs.Direct.PrepPci
open X86.Machine X86Proofs

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {m r : Ram} {rs : Regs}

def widthStack (m : Ram) (rs : Regs) : Ram :=
  memStore (memStore m 0x123fee8 (0x20ae36#64)) 0x123fee0 rs[3]

def pciStack (m : Ram) (rs : Regs) : Ram :=
  let m := memStore m 0x123fee8 (0x20ae40#64)
  let m := memStore m 0x123fee0 rs[5]
  let m := memStore m 0x123fed8 rs[15]
  let m := memStore m 0x123fed0 rs[14]
  let m := memStore m 0x123fec8 rs[12]
  memStore m 0x123fec0 rs[3]

structure WidthSaved (rs : Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fee0 64 = rs[3]
  ret : memLoad m 0x123fee8 64 = 0x20ae36

structure Saved (rs : Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123fec0 64 = rs[3]
  r12 : memLoad m 0x123fec8 64 = rs[12]
  r14 : memLoad m 0x123fed0 64 = rs[14]
  r15 : memLoad m 0x123fed8 64 = rs[15]
  bp : memLoad m 0x123fee0 64 = rs[5]
  ret : memLoad m 0x123fee8 64 = 0x20ae40

theorem width_saved (m : Ram) (rs : Regs) : WidthSaved rs (widthStack m rs) := by
  constructor <;> direct_readback [widthStack]

theorem pci_saved (m : Ram) (rs : Regs) : Saved rs (pciStack m rs) := by
  constructor <;> direct_readback [pciStack]

theorem Saved.keep (h : Saved rs m) (k : Kept 0x123fec0 m r) : Saved rs r :=
  ⟨(k.load _ (by decide)).trans h.bx,(k.load _ (by decide)).trans h.r12,
   (k.load _ (by decide)).trans h.r14,(k.load _ (by decide)).trans h.r15,
   (k.load _ (by decide)).trans h.bp,(k.load _ (by decide)).trans h.ret⟩

theorem width_kept (h : Low m) (rs : Regs) : Kept 0x123fef0 m (widthStack m rs) :=
  ((Kept.refl 0x123fef0 h).push 0x123fee8 0x20ae36 (by decide)).push 0x123fee0 rs[3] (by decide)

theorem pci_kept (h : Low m) (rs : Regs) : Kept 0x123fef0 m (pciStack m rs) := by
  unfold pciStack
  dsimp only
  iterate 6 refine Kept.push ?_ _ _ (by decide)
  exact Kept.refl _ h

end Kernel.Proofs.Direct.PrepPci
