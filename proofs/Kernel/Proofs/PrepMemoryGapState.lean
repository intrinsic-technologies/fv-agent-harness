import Kernel.Proofs.PrepMemoryClear
import Kernel.Proofs.PrepMemoryGapSites

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {m : Ram}
variable {pc ret d u v : Addr} {a b n : Nat} {disp : BitVec 32}

theorem Cleared.top (h : Cleared ret d n x y) (hi : d.toNat+n ≤ 0x1200000) :
    Frame topFrame x.ram y.ram := by
  intro p hp
  unfold topFrame Window at hp
  rw [h.image p (by unfold Window; omega),writeZeros_eq,peek_put _ _ _ _ _ (by omega),
    ite_eq_right (by omega)]

structure GapState (w : InitialWorld) (e : PlatformEnv) (m : Ram) (u v : Addr) (x : View) : Prop where
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  service : x.regs[3] = bump (0x900000+w.elfService.size)
  tools : x.regs[13] = u
  len : x.regs[14] = bump w.elfController.size
  top : x.regs[15] = v
  slot : memLoad x.ram 0x123ffc0 64 = bump (0xb00000+w.elfTools.size)
  saved : Saved w e m x.ram

theorem GapState.ends (h : GapState w e m (bump (0xb00000+w.elfTools.size))
    (bump (0xd00000+w.elfController.size)) x) : Ends w x :=
  ⟨h.sp,h.bp,h.service,h.tools,h.top⟩

theorem GapState.after (h : GapState w e m u v x) (call : Cleared ret d n x y)
    (hi : d.toNat+n ≤ 0x1200000) :
    GapState w e (ramWriteZeros m d n) u v y :=
  ⟨call.sp,(call.regs 5 (by decide) (by decide)).trans h.bp,
    (call.regs 3 (by decide) (by decide)).trans h.service,
    (call.regs 13 (by decide) (by decide)).trans h.tools,
    (call.regs 14 (by decide) (by decide)).trans h.len,
    (call.regs 15 (by decide) (by decide)).trans h.top,
    (top_load (call.top hi) (by decide) (by decide)).trans h.slot,
    call.saved h.saved hi⟩

structure GapArgs (w : InitialWorld) (e : PlatformEnv) (m : Ram) (u v pc : Addr) (a b : Nat)
    (x : View) : Prop extends GapState w e m u v x where
  ip : x.pc = pc
  arg : x.regs[7] = bump a
  zero : x.regs[6] = 0
  size : x.regs[2] = bump (b-a)

theorem GapArgs.run (h : GapArgs w e m u v pc a b x) (site : ClearSite pc ret disp)
    (lo : 0x20d210 ≤ a) (order : a ≤ b) (hi : b ≤ 0x1200000) :
    PrepCert.Cert w l (Fill.cost (b-a)+1) x (fun y =>
      y.pc = ret ∧ GapState w e (clear a b m) u v y ∧ y.regs[12] = x.regs[12]) := by
  have args : ClearArgs pc (bump a) (b-a) x := ⟨h.ip,h.sp,h.arg,h.zero,h.size⟩
  have pos : (bump a).toNat = a := addr_nat (by omega)
  have bound : (bump a).toNat + (b-a) ≤ 0x1200000 := by omega
  apply (args.run site h.saved.bank (.gap h.saved.bank (by omega) bound)).weaken
  intro y post
  exact ⟨post.pc,h.toGapState.after post bound,post.regs 12 (by decide) (by decide)⟩

theorem remaining_len (off cap len : Nat) (sz : len ≤ cap) (lim : cap < 2^32) :
    (BitVec.ofNat 32 cap - (bump len).setWidth 32).setWidth 64 =
      bump ((off+cap)-(off+len)) := by
  have count : ((bump len).setWidth 32).toNat = len := by
    rw [BitVec.toNat_setWidth,bump,addr_nat (by omega),Nat.mod_eq_of_lt (by omega)]
  have full : (BitVec.ofNat 32 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lim]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_sub_of_le (by rw [BitVec.le_def,count,full]; omega),
    count,full,Nat.mod_eq_of_lt (by omega),bump,addr_nat (by omega)]
  omega

theorem controller_end (n : Nat) (bound : n ≤ 0x500000) :
    (leaSpec 32 (bump n + 0xd00000)).setWidth 64 = bump (0xd00000+n) := by
  have eq : bump n + 0xd00000 = bump (0xd00000+n) := by
    rw [bump,bump,BitVec.ofNat_add,BitVec.add_comm]
    rfl
  rw [eq,leaSpec]
  apply BitVec.setWidth_setWidth_eq_self
  change (bump (0xd00000+n)).toNat < 2^32
  rw [bump,addr_nat (by omega)]
  omega

end Kernel.Proofs.Direct.PrepMemory
