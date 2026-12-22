import Kernel.Proofs.FamilyVectorIOLoop
import Kernel.Proofs.PrepQuietReadCopyGuard

namespace Kernel.Proofs.Direct.SlotModel.VectorIO
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

structure Env (i : Fin 16) (t : Addr) (x : View) : Prop where
  lo : 0x1220060 ≤ t.toNat
  hi : t.toNat + 384 ≤ 0x123fff8
  proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i
  ctx : SysRead.Resident x.ram i

variable {i : Fin 16} {t ret : Addr} {x y : View}

theorem Env.below16 (env : Env i t x) : (t - 16 : Addr).toNat = t.toNat - 16 := by
  have := env.lo
  have := t.isLt
  simp [BitVec.toNat_sub]
  omega

theorem Env.below32 (env : Env i t x) : (t - 16 - 16 : Addr).toNat = t.toNat - 32 := by
  have := env.lo
  have := t.isLt
  simp [BitVec.toNat_sub]
  omega

theorem Env.copyArea (env : Env i t x) : Inside Workspace (t-16) 80 := by
  have b := env.below16
  have := env.lo
  have := env.hi
  refine ⟨by omega,by omega,fun p l u => ?_⟩
  unfold Workspace
  omega

theorem shiftLen {v : Addr} (small : v.toNat ≤ 16) : (v <<< 4).toNat = v.toNat * 16 := by
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  omega

theorem copyFrame (h : Caller t ret x) (env : Env i t x) (a : AtCopy t x y) :
    Frame (fun p => ¬ Window (t.toNat+56) 320 p) x.ram y.ram := by
  have := env.hi
  have b56 : (t+56).toNat = t.toNat+56 := addr_sum _ 56 (by omega)
  have b320 : (t+320).toNat = t.toNat+320 := addr_sum _ 320 (by omega)
  have b328 : (t+328).toNat = t.toNat+328 := addr_sum _ 328 (by omega)
  rw [a.mem]
  refine Frame.afterWrite _ _ _
    (Frame.afterWrite _ _ _ ((UserCopy.saved_frame h.upper x).mono ?_) ?_ ?_) ?_ ?_
  · intro p hp w
    apply hp
    unfold Window at *
    omega
  · omega
  · intro p hp l u
    apply hp
    unfold Window
    omega
  · omega
  · intro p hp l u
    apply hp
    unfold Window
    omega

theorem copyKeep (a : AtCopy t x y) (p : Addr) (hp : (peek x.ram p).isSome) :
    (peek y.ram p).isSome := by
  rw [a.mem]
  apply memStore_isSome
  apply memStore_isSome
  unfold UserCopy.saved
  repeat (apply memStore_isSome)
  exact hp

theorem copyRequest (h : Caller t ret x) (env : Env i t x) (a : AtCopy t x y) :
    UserCopy.Bulk.Request x.ram false i x.regs[2] (x.regs[1] <<< 4) (t-16) 0x2028ff y := by
  have b := env.below16
  have := env.lo
  have := env.hi
  have fr := copyFrame h env a
  have top : (t - 16 + 72 : Addr) = t + 56 := by bv_omega
  refine ⟨⟨?_,?_,env.copyArea,?_,by decide⟩,a.procArg.trans env.proc,?_,a.len,
    env.ctx.layout.frame (fr.mono ?_),fr.mono ?_,by omega,by omega⟩
  · rw [a.pc]
    rfl
  · rw [a.sp,top]
  · rw [top,a.mem,read_back _ _ _ (by decide) (by decide)]
  · simp [Direct.UserCopy.Bulk.user,a.src]
  · intro p hp w
    unfold Direct.UserMap.layoutArea Window at *
    omega
  · intro p hp w
    have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at *
    omega

theorem copyLow (h : Caller t ret x) (env : Env i t x) (a : AtCopy t x y)
    (small : x.regs[1].toNat ≤ 16) :
    UserCopy.Bulk.Low i (t+64) (x.regs[1] <<< 4) (t-16) y.ram := by
  have b32 := env.below32
  have := env.lo
  have := env.hi
  have len := shiftLen small
  have b64 : (t+64).toNat = t.toNat+64 := addr_sum _ 64 (by omega)
  have fr := copyFrame h env a
  refine UserCopy.Bulk.Low.ofPresent (env.ctx.tree.frame (fr.mono ?_))
    (fun p hp => copyKeep a p (env.ctx.backed p hp)) ?_ ?_ ?_
    (fun p hp => copyKeep a p (env.ctx.present p hp))
  · intro p hp w
    have := (BootPT.slot_bounds i).1
    unfold SlotInit.pages Window at *
    omega
  · rw [len]
    simpa using h.stack.sub 64 (x.regs[1].toNat*16) (by omega)
  · rw [len,b64]
    omega
  · unfold Separate
    rw [b32,b64,len]
    omega

end Kernel.Proofs.Direct.SlotModel.VectorIO
