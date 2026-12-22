import Kernel.Proofs.UserCopyRunBootLeaf

namespace Kernel.Proofs.Direct.UserCopy.Boot
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open NicExec (GuardCert SafeJournal)
open Kernel.Proofs.Direct.UserCopy.Bulk
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem pushes : SaveSites 0x205b90 := saveSites .toUser
theorem pops : PopSites 0x205c97 := popSites .toUser

namespace Bulk
variable {s ret : Addr} {i : Fin 16} {x y : View}

theorem enter (h : Caller true s ret x) (lo : 0x1220010 ≤ s.toNat) :
    GuardCert 13 x (UserCopy.Bulk.Entry true s x) := by
  have sp : x.regs[4] = s+24+48 := by simpa [BitVec.add_assoc] using h.sp
  have bound := h.stack.1
  have nat : (s+24).toNat = s.toNat+24 := addr_sum s 24 (by omega)
  exact (Boot.saveAt pushes h.pc sp h.upper (by omega)).bind fun _ p =>
    Boot.Bulk.header (wr := true) (s := s) (x := x) p

theorem add (stack : Inside Workspace s 80) (e : UserCopy.Bulk.Entry true s x y) (ne : x.regs[1] ≠ 0)
    (lo : 0x1220010 ≤ s.toNat) : GuardCert 4 y (Added true s x) := by
  have area : Inside Workspace (s+16) 8 := stack.sub 16 8 (by decide)
  have pc := e.pc.trans (ite_eq_right ne)
  have dest : y.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [e.bp]; simp [BitVec.add_assoc]
  have bound := stack.1
  have nat : (s+16).toNat = s.toNat+16 := addr_sum s 16 (by omega)
  apply GuardCert.atPc pc
  journal_direct_step ip205baf with []
  journal_direct_step ip205bb2 with [dest]
  · direct_guard [dest]
  journal_reg_step ip205bba with [dest,e.dst,e.bx]
  journal_direct_jcc32 ip205bbd to 0x205c8f else 0x205bc3
  apply GuardCert.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [e.sp,e.bp,e.proc,e.bx,e.src,e.dst,carry,user,exitPC,checkPC,e.mem,fault]

theorem checkCall (a : Added true s x y) (proc : x.regs[7] = Transport.proc .pinned i)
    (fit : (user true x).toNat + x.regs[1].toNat < 2^64)
    (stack : Inside Workspace (s-8) 8) (lo : 0x62a9dc ≤ (s-8).toNat) :
    GuardCert 10 y (Called true i s x) := by
  have pc := a.pc.trans (ite_eq_right (Nat.not_le.mpr fit))
  have slot : ((bump i.val).setWidth 32).setWidth 64 = bump i.val := by
    apply BitVec.eq_of_toNat_eq
    simp only [bump,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega
  apply GuardCert.atPc pc
  journal_direct_step ip205bc3 with []
  journal_direct_step ip205bc8 with []
  journal_reg_step ip205bcb with [a.proc,proc,UserMap.sub64,Form.sub_value]
  journal_reg_step ip205bce with [a.proc,proc]
  journal_reg_step ip205bd2 with [UserMap.imul32Imm32,Form.mul_value,UserMap.proc_slot32,slot]
  journal_direct_step ip205bd8 with []
  journal_reg_step ip205bdb with [UserMap.proc_slot32,slot]
  journal_direct_step ip205bdd with []
  journal_direct_step ip205be0 with []
  refine GuardCert.call ip205be5 0x207d00 0x205bea (by decide +kernel) (by decide)
    (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · direct_guard [a.sp]
  · simpa [a.sp] using lo
  apply GuardCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [a.sp,a.bp,a.src,a.dst,a.bx,a.upper,a.mem,a.proc,resumePC,user,proc,bump]

theorem finish {v : Addr} (h : Caller true s ret x) (pc : y.pc = exitPC true)
    (sp : y.regs[4] = s) (bp : y.regs[5] = s+64) (get : memLoad y.ram (s+16) 64 = v)
    (w : Words (s+24) ret x y.ram) : GuardCert 9 y (Back s ret v x y) := by
  have area : Inside Inputs (s+16) 8 := (h.stack.sub 16 8 (by decide)).mono fun _ => .inl
  have dest : y.regs[5]+0xffffffffffffffd0#64 = s+16 := by rw [bp]; simp [BitVec.add_assoc]
  apply GuardCert.atPc pc
  journal_read_step ip205c8f with [sp,dest,get]
  · direct_guard [sp,dest,get]
  journal_direct_step ip205c93 with []
  refine GuardCert.weaken (Boot.restoreAt pops rfl ?_ h.upper h.target w) ?_
  · simp [Form.add_value,sp]
  intro t r
  refine ⟨r.pc,?_,?_,r.bx,r.bp,r.r12,r.r13,r.r14,r.r15,r.mem⟩
  · simpa [BitVec.add_assoc] using r.sp
  · rw [r.regs 0 (by decide) (by decide)]
    simpa using get

end Bulk
end Kernel.Proofs.Direct.UserCopy.Boot

namespace Kernel.Proofs.Registry.PC.Checked.UserCopy.Boot
theorem pushes : Stack.SaveSites 0x205b90 :=
  ⟨Direct.UserCopy.Boot.pushes,by unfold Stack.safe; decide⟩
theorem pops : Stack.PopSites 0x205c97 :=
  ⟨Direct.UserCopy.Boot.pops,by unfold Stack.safe; decide⟩

end Kernel.Proofs.Registry.PC.Checked.UserCopy.Boot

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction UserCopy.Boot.Bulk.enter
boundary_direction UserCopy.Boot.Bulk.add
boundary_direction UserCopy.Boot.Bulk.checkCall
boundary_direction UserCopy.Boot.Bulk.finish
end Kernel.Proofs.Direct.LoaderBoundary.Direction
