import Kernel.Proofs.PrepMemoryOrderFacts
import Kernel.Proofs.PrepMemorySlots

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r : Ram} {x y : View}

def controllerSlot (l : Loader) (r : Ram) := memStore r 0x123ffb8 (source l 3)

def toolsSlots (w : InitialWorld) (r : Ram) :=
  memStore (memStore r 0x123ff98 (bump w.elfTools.size)) 0x123ffc0 (bump (0xb00000+w.elfTools.size))

def orderSlots (w : InitialWorld) (l : Loader) (r : Ram) := toolsSlots w (controllerSlot l r)

def orderKept (p : Addr) := Outside 0x123ff98 0x123ffa0 p ∧ Outside 0x123ffb8 0x123ffc8 p

theorem order_frame (w : InitialWorld) (l : Loader) (r : Ram) :
    Frame orderKept r (orderSlots w l r) := by
  unfold orderSlots toolsSlots controllerSlot
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ (.refl _) (by decide) ?_) (by decide) ?_) (by decide) ?_
  all_goals
    intro p hp lo hi
    unfold orderKept Outside at hp
    simp only [BitVec.reduceToNat] at lo hi
    omega

theorem order_load (w : InitialWorld) (l : Loader) (r : Ram) (a : Addr) (n : Nat)
    (lo : 0x100000 ≤ a.toNat) (hi : a.toNat+n/8 ≤ 0x1240000)
    (out : a.toNat+n/8 ≤ 0x123ff98 ∨
      (0x123ffa0 ≤ a.toNat ∧ a.toNat+n/8 ≤ 0x123ffb8) ∨ 0x123ffc8 ≤ a.toNat) :
    memLoad (orderSlots w l r) a n = memLoad r a n := by
  apply (order_frame w l r).load
  refine ⟨by omega,by omega,?_⟩
  intro p hp hl
  unfold orderKept Outside
  omega

theorem controllerSlot.tools (t : FileTable w l r) :
    (memLoad (controllerSlot l r) 0x123ff84 32).setWidth 64 = bump w.elfTools.size := by
  rw [controllerSlot,read_past _ _ _ _ _ (by unfold Separate; decide)]
  exact t.toolsSize

theorem order_controller (w : InitialWorld) (l : Loader) (r : Ram) :
    memLoad (orderSlots w l r) 0x123ffb8 64 = source l 3 := by
  rw [orderSlots,toolsSlots,read_past _ _ _ _ _ (by unfold Separate; decide),
    read_past _ _ _ _ _ (by unfold Separate; decide),controllerSlot,word64_at]

theorem order_end (w : InitialWorld) (l : Loader) (r : Ram) :
    memLoad (orderSlots w l r) 0x123ffc0 64 = bump (0xb00000+w.elfTools.size) :=
  by rw [orderSlots,toolsSlots,word64_at]

theorem order_len (w : InitialWorld) (l : Loader) (r : Ram) :
    memLoad (orderSlots w l r) 0x123ff98 64 = bump w.elfTools.size := by
  rw [orderSlots,toolsSlots,read_past _ _ _ _ _ (by unfold Separate; decide),word64_at]

structure Indexed (w : InitialWorld) (l : Loader) (e : PlatformEnv) (m r : Ram) : Prop where
  table : FileTable w l r
  params : PrepParams.Result e r
  count : memLoad r 0x123ffb0 64 = bump 4
  ret : memLoad r 0x123fff8 64 = 0x20034b
  frame : Frame OffStack m r
  bank : Bank r

theorem Indexed.slots (h : Indexed w l e m r) : Slots w l e (orderSlots w l r) := by
  refine ⟨h.params.frame ((order_frame w l r).mono ?_),?_,?_,?_,?_,order_len _ _ _,
    ?_,order_controller _ _ _,order_end _ _ _,?_⟩
  · intro p hp
    unfold orderKept Outside
    unfold Window at hp
    omega
  · rw [order_load w l r 0x123ff50 32 (by decide) (by decide) (by decide),h.table.service]
  · intro ne
    rw [order_load w l r 0x123ff60 32 (by decide) (by decide) (by decide),h.table.host ne]
  · rw [order_load w l r 0x123ff88 32 (by decide) (by decide) (by decide),h.table.hostSize]
  · rw [order_load w l r 0x123ff8c 32 (by decide) (by decide) (by decide),h.table.controllerSize]
  · rw [order_load w l r 0x123ffb0 64 (by decide) (by decide) (by decide),h.count]
  · rw [order_load w l r 0x123fff8 64 (by decide) (by decide) (by decide),h.ret]

theorem Indexed.files (h : Indexed w l e m r) (ram : y.ram = orderSlots w l r)
    (sp : y.regs[4] = 0x123fef0) (bp : y.regs[5] = 0x123fff0)
    (service : y.regs[3] = bump (0x900000+w.elfService.size)) (tools : y.regs[14] = source l 1)
    (len : y.regs[15] = bump w.elfService.size) : Files w l e m y := by
  refine ⟨sp,bp,service,tools,len,ram.symm ▸ h.slots,?_,?_⟩
  · rw [ram]
    apply h.frame.trans
    apply (order_frame w l r).mono
    intro p hp
    unfold OffStack Outside at hp
    unfold orderKept Outside
    omega
  · rw [ram]
    unfold orderSlots toolsSlots controllerSlot
    exact LoaderSpan.backed_store (LoaderSpan.backed_store
      (LoaderSpan.backed_store h.bank _ _) _ _) _ _

end Kernel.Proofs.Direct.PrepMemory
