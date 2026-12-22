import Kernel.Proofs.SysCallDup2StoreRetention

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees.Transport (fdAddr)
open Kernel.Spec.Guarantees Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.FdPipe.Linked
open Kernel.Proofs.Direct.FsRun (number fd_low Balanced)
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (Retains Survivors ObjectArea PutEffect Room)
open Kernel.Proofs.Direct.SlotModel.FsRun.Fcntl (Valid counted file flags Stack Caller)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
local notation "lm" => KernelLinkMap.pinned

variable {m n r : Ram} {i : Fin 16} {d : Fin 32} {x y : View} {p : Fin 16} {ret : Addr}

theorem RetainsExcept.after (h : Retains m n) (g : RetainsExcept i d n r) : RetainsExcept i d m r := by
  refine ⟨?_,h.files.trans g.files⟩
  intro q f ne nz
  obtain ⟨lo,full⟩ := g.slot q f ne nz
  have old : number n q f ≠ 0 := by unfold number at nz ⊢; rw [← lo]; exact nz
  obtain ⟨lo',full'⟩ := h.slot q f old
  exact ⟨lo.trans lo',full.trans full'⟩

theorem frame_retains (b : Body x y) (c : Caller x p ret) :
    Retains x.ram (frame (x.regs[4]-40) y) := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have bound := area.1
  rw [← b.ram]
  refine Retains.of_high ((frame_frame area y).mono fun a ha w => ?_)
  unfold Window at w
  omega

theorem source_live (b : Body x y) (c : Caller x p ret) (bal : Balanced x.ram)
    (small6 : x.regs[6].toNat < 32) (ok : Valid (file x.ram p x.regs[6])) :
    (openFile (frame (x.regs[4]-40) y)
      ⟨(file y.ram p y.regs[6]).toNat-1,by rw [file_body b]; have := ok.2; omega⟩).refs ≠ 0 := by
  obtain ⟨area,low⟩ := stackArea c.stack
  have v := ok
  rw [← file_body b] at v
  have small6' : y.regs[6].toNat < 32 := by rw [b.regs 6 (by decide) (by decide)]; exact small6
  let src : Fin 128 := ⟨(file y.ram p y.regs[6]).toNat-1,by have := v.2; omega⟩
  have hs := src.isLt
  have fw : Frame (Window (0x211d60 + 24*src.val) 4) y.ram (frame (x.regs[4]-40) y) :=
    (frame_frame area y).mono fun q hq => by unfold Window at hq ⊢; have := area.1; omega
  show (openFile _ src).refs ≠ 0
  rw [refs_frame src fw,b.ram]
  apply live_of_slot bal p ⟨y.regs[6].toNat,small6'⟩ src
  rw [slot_u16 x.ram p small6']
  show _ = ((file y.ram p y.regs[6]).toNat - 1) + 1
  have w := v.1
  rw [b.ram] at w ⊢
  omega

theorem empty_retains (b : Body x y) (c : Caller x p ret) (bal : Balanced x.ram)
    (small6 : x.regs[6].toNat < 32) (small2 : x.regs[2].toNat < 32)
    (ok : Valid (file x.ram p x.regs[6])) :
    RetainsExcept p ⟨x.regs[2].toNat,small2⟩ x.ram (emptyRam x y p) := by
  have okn : Valid (file y.ram p y.regs[6]) := by rw [file_body b]; exact ok
  unfold emptyRam
  exact RetainsExcept.after ((frame_retains b c).trans (counted_retains okn (source_live b c bal small6 ok)))
    (install_retains small2 _ _ _)

theorem release_retains (b : Body x y) (c : Caller x p ret) (bal : Balanced x.ram)
    (deep : 0x1220060 ≤ x.regs[4].toNat)
    (small6 : x.regs[6].toNat < 32) (small2 : x.regs[2].toNat < 32)
    (ok : Valid (file x.ram p x.regs[6])) {bp bx : Addr} {j : Fin 128} {words : Nat} {mid : Ram}
    (put : PutEffect (callRam x y p) ((x.regs[4]-40)-8) bp bx j words mid) (a : BitVec 16)
    (f : BitVec 8) :
    RetainsExcept p ⟨x.regs[2].toNat,small2⟩ x.ram (Fcntl.put mid p x.regs[2] a f) := by
  have okn : Valid (file y.ram p y.regs[6]) := by rw [file_body b]; exact ok
  have stk := c.stack
  unfold Stack at stk
  have sdown : (x.regs[4]-40).toNat = x.regs[4].toNat - 40 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 40 ≤ x.regs[4].toNat; omega))]
    rfl
  have st : Room (x.regs[4]-40) 48 := by unfold Room; omega
  have down : ((x.regs[4]-40)-8).toNat = x.regs[4].toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 8 ≤ (x.regs[4]-40).toNat; omega)),
      sdown]
    change x.regs[4].toNat - 40 - 8 = _
    omega
  have pushR : Retains (Fcntl.put (counted (frame (x.regs[4]-40) y) (file y.ram p y.regs[6])) p
      x.regs[2] 0 0) (callRam x y p) := by
    unfold callRam
    refine Retains.of_high (Frame.afterWrite _ _ _ (.refl _) (by omega) ?_)
    intro q hq lo _
    rw [down] at lo
    omega
  exact RetainsExcept.after
    (((frame_retains b c).trans (counted_retains okn (source_live b c bal small6 ok))).trans
      ((clear_retains small2 _).trans (pushR.trans (putEffect_retains put (Room.next st)))))
    (install_retains small2 _ _ _)

end Kernel.Proofs.Direct.SlotModel.FsRun.Dup2
