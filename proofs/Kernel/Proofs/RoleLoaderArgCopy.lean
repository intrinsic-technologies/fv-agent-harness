import Kernel.Proofs.RoleLoaderArgs
import Kernel.Proofs.ProcessRunGuard
import Kernel.Proofs.PrepCopyBus

noncomputable section

namespace Kernel.Proofs.Direct.RoleLoader
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem ip201643 : Site 0x201643 (ProcessRun.cmpDword (.rip 0xf4c6) 0x1f) :=
  ⟨ProcessRun.cmpDword_ok _ _ (by unfold AddrMode.Valid; decide) rfl rfl,
    ProcessRun.cmpDword_local _ _,by decide +kernel,by intro s t; rfl⟩

structure ArgCopyCall (r : Role) (y z : View) : Prop where
  pc : z.pc = 0x206e60
  sp : z.regs[4] = 0x123ff48
  dst : z.regs[7] = 0x210b20
  src : z.regs[6] = r.argv0
  len : z.regs[2] = bump r.nameSize
  r14 : z.regs[14] = bump r.nameSize
  bp : z.regs[5] = y.regs[5]
  bx : z.regs[3] = y.regs[3]
  mem : z.ram = memStore y.ram 0x123ff48 0x20167c#64

def ArgCopyKeep (p : Addr) := ¬ Window 0x210b10 24 p ∧ ¬ Window 0x123ff40 16 p

def Role.nameByte (r : Role) (j : Nat) := fixedAt (r.argv0 + bump j)

structure ArgCopied (r : Role) (x z : View) : Prop where
  pc : z.pc = 0x20167c
  sp : z.regs[4] = 0x123ff50
  bp : z.regs[5] = x.regs[5]
  bx : z.regs[3] = x.regs[3]
  r14 : z.regs[14] = bump r.nameSize
  empty : EmptyArgs z.ram
  name : Bytes z.ram 0x210b20 r.nameSize r.nameByte
  frame : Frame ArgCopyKeep x.ram z.ram

variable {r : Role} {x y z t : View} {m : Ram}

theorem arg_capacity (pc : y.pc = 0x201643) (empty : EmptyArgs y.ram) :
    Cert 2 y (fun z => z.pc = 0x20164c ∧ z.regs = y.regs ∧ z.ram = y.ram) := by
  apply Cert.atPc pc
  refine Cert.issue ip201643 rfl ?_ fun _ => ?_
  · exact (by direct_bounds : Inside Inputs 0x210b10 4)
  change Cert 1 ⟨0x20164a,y.regs,(cmpSpec (memLoad y.ram 0x210b10 32) 31).store y.flags,y.ram⟩ _
  rw [empty.argc]
  loader_arg_branch []
  exact .done ⟨rfl,rfl,rfl⟩

theorem arg_limit (r : Role) :
    condHolds 2#4 (cmpSpec (bump r.nameSize + 0xfffffffffffff000#64)
      0xffffffffffffefff#64) = false := by cases r <;> decide +kernel

theorem arg_copy_call (a : ArgReady r x y) : Cert 12 y (ArgCopyCall r y) := by
  refine (arg_capacity a.pc a.empty).bind (m := 10) fun z h => ?_
  obtain ⟨pc,regs,ram⟩ := h
  have push : z.regs[4]-8#64 = 0x123ff48#64 := by rw [regs,a.sp]; decide
  have size : z.regs[0] = bump r.nameSize := by rw [regs,a.size]
  have used : memLoad z.ram 0x210b18#64 64 = 0#64 := by rw [ram]; exact a.empty.len
  apply Cert.atPc pc
  loader_arg_limit [used,size]
  simp only [arg_limit,Bool.false_eq_true,ite_false]
  loader_arg_copy [push]
  rw [push,ram]
  apply Cert.done
  refine ⟨rfl,by simp,by simp,?_,?_,?_,?_,?_,rfl⟩
  · simp [regs,a.r14]
  · simp [size]
  · simp [size]
  · simp [regs]
  · simp [regs]

theorem ArgCopyCall.frame (c : ArgCopyCall r y z) :
    Frame (fun p => ¬ Window 0x123ff48 8 p) y.ram z.ram := by
  rw [c.mem]
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp ⟨lo,hi⟩

theorem ArgCopyCall.caller (c : ArgCopyCall r y z) :
    PrepCopy.Bus.Caller 0x123ff40 0x20167c 0x210b20 r.argv0 r.nameSize z := by
  have short := r.short
  have rom := r.rom
  have addr : inRO r.argv0 := rom.2.2 _ (by omega) (by omega)
  unfold inRO at addr
  have area : Inside Workspace 0x210b20 8 := by direct_bounds
  refine ⟨c.pc,c.sp,c.dst,c.src,c.len,by direct_bounds,by decide,?_,
    fun _ => ?_,fun _ => ?_,?_,?_,?_⟩
  · rw [c.mem]; exact word64_at _ _ _
  · exact ⟨by have := rom.1; omega,rom.2.1,fun p lo hi => Inputs.rom (rom.2.2 p lo (by omega))⟩
  · exact ⟨by have := area.1; omega,area.2.1,fun p lo hi => area.2.2 p lo (by omega)⟩
  all_goals
    intro _
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega

variable [Kernel.Proofs.NetworkConfig]

theorem Role.nameBytes (r : Role) (code : Immutable m) :
    Bytes m r.argv0.toNat r.nameSize r.nameByte := by
  intro j hj
  rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have addr := r.fixed.byte j (by omega)
  exact (code _ (.inr addr.1)).trans (congrArg some (atPhysical_fixed addr))

theorem ArgCopyCall.finish (c : ArgCopyCall r y z) (a : ArgReady r x y)
    (code : Immutable z.ram)
    (done : PrepCopy.Bus.Post 0x123ff40 0x20167c 0x210b20 r.argv0 r.nameSize z t) :
    ArgCopied r x t := by
  have short := r.short
  refine ⟨done.pc,done.sp,(done.regs 5 (by decide) (by decide)).trans (c.bp.trans a.bp),
    (done.regs 3 (by decide) (by decide)).trans (c.bx.trans a.bx),
    (done.regs 14 (by decide) (by decide)).trans c.r14,
    a.empty.frame ((c.frame.mono ?_).trans (done.frame.mono ?_)),
    done.copied.bytes (r.nameBytes code),
    (a.frame.mono ?_).trans ((c.frame.mono ?_).trans (done.frame.mono ?_))⟩
  all_goals
    intro p hp
    try unfold ArgCopyKeep at hp
    unfold Window at hp
    first | unfold PrepCopy.outside | unfold ArgKeep | skip
    unfold Window
    try simp only [BitVec.reduceToNat]
    omega

theorem copy_arg (a : ArgReady r x y) (code : Immutable x.ram) :
    Cert (12+PrepCopy.Bus.cost r.nameSize) y (ArgCopied r x) := by
  refine (arg_copy_call a).bind fun z c => ?_
  have rom : Immutable z.ram := by
    refine code.frame ((a.frame.mono ?_).trans (c.frame.mono ?_))
    all_goals
      intro p hp; unfold imm inRO inText at hp
      try unfold ArgKeep
      unfold Window; omega
  exact (PrepCopy.Bus.memcpy c.caller).weaken fun _ done => c.finish a rom done

end Kernel.Proofs.Direct.RoleLoader
