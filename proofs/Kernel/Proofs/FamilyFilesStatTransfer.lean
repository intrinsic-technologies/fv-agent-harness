import Kernel.Proofs.FamilyFilesStatCopy
import Kernel.Proofs.SlotCopyRxCheck
import Kernel.Proofs.UserCopyRunLowPolicy
import Kernel.Proofs.NicAdminMacPhysKeep
import Kernel.Proofs.NicAdminMacTrackRxSource

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {i : Fin 16} {proc va stride ret : Addr}
    {x y z u : View} {m : Ram} {rs : Direct.ProcessRun.Regs}

theorem Copy32.request (a : Copy32 proc va stride ret x)
    (caller : proc = Transport.proc KernelLinkMap.pinned i)
    (data : Direct.UserMap.LayoutWords x.ram) (target : ret.toNat < 2^30) :
    UserCopy.Bulk.Request x.ram true i va 32 0x123fe80 ret x := by
  refine ⟨⟨a.pc,a.sp,?_,a.fetch,target⟩,a.caller.trans caller,?_,a.len,data,.refl _,by decide,by decide⟩
  · refine ⟨by decide,by decide,fun p lo hi => ?_⟩
    unfold Workspace
    simp only [BitVec.reduceToNat] at lo hi
    omega
  · simp [Direct.UserCopy.Bulk.user,a.dest]

theorem Copy32.outside (a : Copy32 proc va stride ret x) : StackCopy.RxOutAt x.regs[2] := by
  rw [a.src]
  unfold StackCopy.RxOutAt
  decide

theorem copy32Low (tree : UserState.Tree m i) (backed : UserRun.SlotBacked m i)
    (present : Present m) : UserCopy.Bulk.Low i 0x123fed8 32 0x123fe80 m := by
  refine UserCopy.Bulk.Low.ofPresent tree backed ⟨by decide,by decide,fun p lo hi => ?_⟩
    (by decide) (by decide) present
  unfold Workspace
  simp only [BitVec.reduceToNat] at lo hi
  omega

theorem copy32Nat (k : Nat) (hk : k < (32 : Addr).toNat) :
    ((0x123fed8 : Addr) + bump k).toNat = 0x123fed8 + k := by
  change k < 32 at hk
  change (0x123fed8#64 + BitVec.ofNat 64 k).toNat = _
  rw [← BitVec.ofNat_add,addr_nat (by omega)]

theorem copy32Public (k : Nat) (hk : k < (32 : Addr).toNat) :
    ¬ Kernel.Spec.PageTable.privatePage.contains ((0x123fed8 : Addr) + bump k) := by
  intro hit
  have lo := (UserState.slot_high (UserRun.private_slot hit)).1
  rw [copy32Nat k hk] at lo
  change k < 32 at hk
  omega

theorem copy32Free (k : Nat) (hk : k < (32 : Addr).toNat) :
    ¬ SysTransition.PhysKeep ((0x123fed8 : Addr) + bump k) := by
  apply SysTransition.PhysKeep.not_high
  rw [copy32Nat k hk]
  omega

abbrev Copy32Result (i : Fin 16) (va ret : Addr) (x : View) :=
  Direct.UserCopy.Bulk.Result true i va 0x123fed8 32 0x123fe80 ret x

def copy32Keep (p : Addr) := Inputs p ∧ ¬ Window 0x123fe70 136 p

theorem copy32Frame (res : Copy32Result i va ret x y) : Frame copy32Keep x.ram y.ram := by
  apply res.frame.mono
  rintro p ⟨inp,out⟩
  constructor
  · unfold Direct.UserCopy.Bulk.scratch Window
    rw [show ((0x123fe80 : Addr) - 16).toNat = 0x123fe70 from rfl]
    unfold Window at out
    omega
  · intro d
    have c : (c6iMetalLayout.slotRange i).contains p := by
      simpa [Direct.UserCopy.Bulk.dest] using d
    have := Direct.UserCopy.Bulk.slot_high c
    unfold Inputs InitialArg Direct.Workspace inData BootPT.area inBSS ModuleInput at inp
    omega

theorem copy32Saved {t : Ram} (fr : Frame copy32Keep m t) (a : Addr)
    (lo : 0x123fef8 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x1240000) :
    memLoad t a 64 = memLoad m a 64 := by
  apply fr.load
  refine ⟨by omega,by omega,fun p l u => ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),?_⟩⟩
  unfold Window
  omega

structure Copied32 (m : Ram) (stride ret : Addr) (u : View) : Prop where
  pc : u.pc = ret
  sp : u.regs[4] = 0x123fed0
  r15 : u.regs[15] = stride
  nonblocking : u.regs[0] ≠ KernelObjects.Dispatch.kBlock
  frame : Frame copy32Keep m u.ram

theorem Copy32.copied (a : Copy32 proc va stride ret x) (before : Frame statKeep m x.ram)
    (res : Copy32Result i va ret x y) (fr : Frame Inputs y.ram u.ram)
    (pc : u.pc = y.pc) (regs : u.regs = y.regs) : Copied32 m stride ret u := by
  refine ⟨pc.trans res.pc,by rw [regs,res.sp]; rfl,by rw [regs,res.r15,a.r15],?_,?_⟩
  · rw [regs]
    rcases res.classify with ok | fault
    · rw [ok]
      decide
    · rw [fault]
      decide
  · refine ((before.mono ?_).trans (copy32Frame res)).trans (fr.mono fun _ hp => hp.1)
    rintro p ⟨inp,out⟩
    refine ⟨inp,?_⟩
    unfold Window at *
    omega

theorem Copied32.finishStat (a : StatResolved rs m z) (out : Copied32 z.ram rs[15] 0x204302 u) :
    Framed.Proof 5 u (StatReturn rs u.ram u.regs[0]) :=
  StatExit.finish ⟨out.pc,out.sp,out.r15,rfl,rfl⟩
    ((copy32Saved out.frame _ (by decide) (by decide)).trans a.saved)
    ((copy32Saved out.frame _ (by decide) (by decide)).trans a.ret)

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
