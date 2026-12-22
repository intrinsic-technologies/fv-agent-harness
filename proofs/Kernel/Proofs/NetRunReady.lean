import Kernel.Proofs.NetRunReadySites
import Kernel.Proofs.HighCertCopies
import Kernel.Proofs.DwordCompareSharedSlot
import Kernel.Proofs.NetRunRxPoll

namespace Kernel.Proofs.Direct.SlotModel.NetRun.Ready
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret : Addr} {x y : View}

structure Caller (s ret : Addr) (x : View) : Prop where
  sp : x.sp = s
  room : Inside Workspace (s-8) 8
  stack : Inside Inputs s 8
  fetch : memLoad x.ram s 64 = ret
  low : ret.toNat < 2^30

structure Returned (s ret : Addr) (x y : View) : Prop where
  pc : y.pc = ret
  sp : y.regs[4] = s+8
  keep : KeepsRegs [0,1,2,4,6,7,8,9,10,11] x.regs y.regs
  frame : Frame (fun p => ¬ Window (s.toNat-8) 8 p) x.ram y.ram
  backed : Direct.HighCert.Backing x.ram y.ram

def saved (s : Addr) (x : View) : Ram := memStore x.ram (s-8) x.regs[5]

theorem Caller.offset (call : Caller s ret x) : (s-8).toNat = s.toNat-8 :=
  BitVec.toNat_sub_of_le (BitVec.le_def.mpr (Nat.le_trans (by decide) call.stack.2.1))

theorem Caller.frame (call : Caller s ret x) :
    Frame (fun p => ¬ Window (s.toNat-8) 8 p) x.ram (saved s x) := by
  have bound := call.room.1
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro p hp lo hi
  rw [call.offset] at lo hi
  exact hp ⟨lo,hi⟩

theorem Caller.target (call : Caller s ret x) : memLoad (saved s x) s 64 = ret := by
  have bound := call.stack.1
  have base := call.stack.2.1
  unfold saved
  rw [read_past _ _ _ _ _ (by unfold Separate; rw [call.offset]; omega)]
  exact call.fetch

structure Pushed (s : Addr) (x y : View) : Prop where
  sp : y.regs[4] = s-8
  keep : KeepsRegs [0,1,4,5] x.regs y.regs
  mem : y.ram = saved s x

theorem popRet {pc : Addr} (pop : Site pc (Form.pop 0x5d)) (leave : Site (pc+1) Form.ret)
    (call : Caller s ret x) (ip : y.pc = pc) (h : Pushed s x y) :
    Cert 2 y (Returned s ret x) := by
  have bp : memLoad y.ram (s-8) 64 = x.regs[5] := by
    rw [h.mem]
    exact (WordAt.write _ _ _).read
  have target : memLoad y.ram s 64 = ret := h.mem.symm ▸ call.target
  apply Cert.atPc ip
  slot_step pop with [h.sp,BitVec.sub_add_cancel,bp]
  · exact call.room.mono fun _ => Workspace.input
  refine Cert.retTo leave ret call.low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg] using call.stack
  · simpa [View.sp,View.reg] using target
  apply Cert.done
  refine ⟨rfl,by simp [View.sp,View.put,View.reg],?_,?_,?_⟩
  · intro j hj keep
    have k0 : j ≠ 0 := fun e => keep (by simp [e])
    have k1 : j ≠ 1 := fun e => keep (by simp [e])
    have k4 : j ≠ 4 := fun e => keep (by simp [e])
    by_cases k5 : j = 5
    · subst j
      simp [View.put]
      exact bp
    · simp [View.put,Ne.symm k4,Ne.symm k5]
      exact h.keep j hj (by simp [k0,k1,k4,k5])
  · change Frame _ x.ram y.ram
    rw [h.mem]
    exact call.frame
  · change Direct.HighCert.Backing x.ram y.ram
    rw [h.mem]
    exact memStore_isSome _ _ _

theorem online {n : Nat} {Q : View → Prop} {pc next : Addr} {d : BitVec 32}
    (site : Site pc (Direct.ProcessRun.cmpDword (.rip d) 0))
    (addr : pc+7+d.signExtend 64 = 0x62a9d8) (succ : pc+7 = next) (ip : x.pc = pc)
    (cont : Cert n ⟨next,x.regs,(cmpSpec (memLoad x.ram 0x62a9d8 32) 0).store x.flags,
      x.ram⟩ Q) : Cert (n+1) x Q := by
  refine .issue site ip ?_ fun _ => ?_
  · change Inside Inputs (x.pc+7+d.signExtend 64) 4
    rw [ip,addr]
    direct_bounds
  · change Cert n ⟨x.pc+7,x.regs,(cmpSpec (memLoad x.ram
      (x.pc+7+d.signExtend 64) 32) 0).store x.flags,x.ram⟩ Q
    rw [ip,addr,succ]
    exact cont

theorem rxGate (ip : x.pc = 0x209690) :
    Cert 2 x (· = Direct.ProcessRun.tested x.regs x.flags x.ram
      (memLoad x.ram 0x62a9d8 32) 0x2096c6 0x209699) := by
  refine online (next := 0x209697) DwordCompare.ip209690 (by decide +kernel) rfl ip ?_
  refine Cert.jcc ip209697 0x2096c6 0x209699 rfl rfl (by decide) rfl ?_
  apply Cert.done
  simp only [StatusFlags.ofRFLAGS_store,Direct.ProcessRun.cap_zero,beq_iff_eq,
    Direct.ProcessRun.tested]

theorem rxOffline (ip : x.pc = 0x209690) (call : Caller s ret x)
    (off : memLoad x.ram 0x62a9d8 32 = 0) : Cert 4 x (Returned s ret x) := by
  have sp : x.regs[4] = s := call.sp
  refine (rxGate ip).bind (m := 2) ?_
  rintro _ rfl
  simp only [Direct.ProcessRun.tested,off,↓reduceIte]
  slot_step ip2096c6 with []
  refine Cert.retTo ip2096c8 ret call.low rfl ?_ ?_ ?_
  · simpa [View.sp,View.reg,sp] using call.stack
  · simpa [View.sp,View.reg,sp] using call.fetch
  apply Cert.done
  refine ⟨rfl,by simp [View.sp,View.put,View.reg,sp],?_,Frame.refl _,fun _ h => h⟩
  intro j hj keep
  have k0 : j ≠ 0 := fun e => keep (by simp [e])
  have k4 : j ≠ 4 := fun e => keep (by simp [e])
  simp [View.put,Ne.symm k0,Ne.symm k4]

structure AtTest (s : Addr) (x y : View) : Prop extends Pushed s x y where
  pc : y.pc = 0x2096b2
  rcx : ∃ h, y.regs[1] = Rx.index h

theorem rxReturn (call : Caller s ret x) (ip : y.pc = 0x2096bc) (h : Pushed s x y) :
    Cert 5 y (Returned s ret x) := by
  apply Cert.atPc ip
  slot_step ip2096bc with [Direct.PrepCert.Form.setByte,Direct.PrepParams.byteWrite]
  slot_step ip2096bf with [Rx.xorBytes,Direct.PrepParams.byteAlu,Direct.PrepParams.low_byte]
  slot_step ip2096c1 with [Direct.PrepCert.Form.extendByte,Direct.PrepParams.byteWrite]
  refine popRet ip2096c4 ip2096c5 call rfl ⟨by simp [h.sp],h.keep.trans ?_,h.mem⟩
  intro j hj keep
  simp at keep
  simp [Ne.symm keep.1,Ne.symm keep.2.1]

end Kernel.Proofs.Direct.SlotModel.NetRun.Ready
