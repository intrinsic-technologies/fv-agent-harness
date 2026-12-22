import Kernel.Proofs.FamilyFilesStatSites
import Kernel.Proofs.FamilyFilesChmodFramed
import Kernel.Proofs.FamilyFilesResolveEntry

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

def statStack (rs : Direct.ProcessRun.Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore m 0x123ff10 rs[5]) 0x123ff08 rs[14])
    0x123ff00 rs[3]) 0x123fec8 (0x204282 : Addr)

structure StatCall (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x203f10
  sp : y.regs[4] = 0x123fec8
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[7] = rs[7]
  path : y.regs[6] = rs[6]
  buf : y.regs[2] = 0x629300
  dir : y.regs[1] = 0x123fef8
  ino : y.regs[8] = 0x123fefc
  name : y.regs[9] = 0x629400
  bx : y.regs[3] = rs[2]
  caller : y.regs[14] = rs[7]
  stride : y.regs[15] = rs[15]
  mem : Frame Inputs (statStack rs m) y.ram

slot_driver_checked_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked statCheck
slot_driver_framed_in Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Checked
  Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.Framed statCheck

theorem statCall (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    Framed.Proof 14 ⟨0x204250,rs,fl,m⟩ (StatCall rs m) := by
  apply AvoidCert.bind (k := 12) (Framed.statCheck rs fl m i proc)
  rintro _ rfl
  simp only [tested,cap,↓reduceIte]
  slot_avoid_step (stamp _ _ ip204259 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip20425a rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip20425d rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip20425f rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ ip204260 rfl sameMx rfl) with
    [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ ip204264 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip204267 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip20426b rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip20426f rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ ip204274 rfl sameMx rfl) with
    [sp,Direct.Form.imm32X,Direct.Form.assign]
  slot_avoid_step (stamp _ _ ip20427a rfl sameMx rfl) with [sp]
  refine AvoidCert.call (stamp _ _ ip20427d rfl sameMx rfl) 0x203f10 0x204282
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact Frame.refl _ | rfl | simp

variable {rs : Direct.ProcessRun.Regs} {m : Ram} {x y z : View}

theorem StatCall.transfer (c : StatCall rs m x) (mt : Matches x y) :
    StatCall rs m y := by
  refine ⟨mt.pc.trans c.pc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,c.mem.trans mt.mem⟩
  all_goals rw [mt.regs]
  all_goals first
    | exact c.sp | exact c.bp | exact c.proc | exact c.path | exact c.buf
    | exact c.dir | exact c.ino | exact c.name | exact c.bx | exact c.caller | exact c.stride

theorem StatCall.outputs (c : StatCall rs m x) : Resolve.Outputs x 0x123fe10 := by
  constructor <;> simp only [c.dir,c.ino] <;> decide

theorem StatCall.fetch (c : StatCall rs m x) : memLoad x.ram 0x123fec8 64 = 0x204282 := by
  refine (c.mem.load (n := 64) ((stack_ws _ (by decide) (by decide)).mono
    (fun _ => Workspace.input))).trans ?_
  exact word64_at _ _ _

theorem StatCall.frame (c : StatCall rs m x) :
    Frame (fun p => Inputs p ∧ ¬ Scratch p) m x.ram := by
  have spills : Frame (fun p => ¬ Scratch p) m (statStack rs m) := by
    unfold statStack
    exact scratch_store _ (scratch_store _ (scratch_store _ (scratch_store _ (.refl _)
      (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
  exact (spills.mono fun _ hp => hp.2).trans (c.mem.mono fun _ hp => hp.1)

structure StatResolved (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x204282
  sp : y.regs[4] = 0x123fed0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = rs[2]
  caller : y.regs[14] = rs[7]
  stride : y.regs[15] = rs[15]
  saved : memLoad y.ram 0x123ff00 64 = rs[3]
  ret : memLoad y.ram 0x123ff18 64 = 0x200cae
  nonblocking : y.regs[0] ≠ 0x4000000000000000
  frame : Frame (fun p => Inputs p ∧ ¬ Scratch p) m y.ram
  success : y.regs[0] = 0 → (memLoad y.ram 0x123fefc 32).toNat < 256 ∨
    memLoad y.ram 0x123fefc 32 = 0xffffffff

theorem StatCall.resolved (c : StatCall rs m x) (word : memLoad m 0x123ff18 64 = 0x200cae)
    (post : Resolve.Post x 0x123fe10 0x204282 y) (mt : Matches y z) :
    StatResolved rs m z := by
  have fr : Frame (fun p => Inputs p ∧ ¬ Scratch p) m z.ram := by
    refine (c.frame.trans (post.frame.mono ?_)).trans (mt.mem.mono fun _ hp => hp.1)
    intro p hp
    unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
    rw [c.buf,c.name,c.dir,c.ino]
    have outside := hp.2
    unfold Scratch Window at outside
    unfold Window
    simp only [BitVec.reduceToNat]
    omega
  refine ⟨mt.pc.trans post.pc,by rw [mt.regs,post.sp]; rfl,by rw [mt.regs,post.bp,c.bp],
    by rw [mt.regs,post.bx,c.bx],by rw [mt.regs,post.r14,c.caller],
    by rw [mt.regs,post.r15,c.stride],?_,?_,by rw [mt.regs]; exact post.nonblocking,fr,?_⟩
  · have mem : Inside Inputs 0x123ff00 8 :=
      (stack_ws _ (by decide) (by decide)).mono (fun _ => Workspace.input)
    have save : Inside (Resolve.outside x 0x123fe10) 0x123ff00 8 := by
      refine ⟨by decide,by decide,?_⟩
      intro p lo hi
      unfold Resolve.outside Resolve.scratchSafe Resolve.OutsideCopy
      rw [c.buf,c.name,c.dir,c.ino]
      unfold Window
      simp only [BitVec.reduceToNat] at *
      omega
    rw [mt.mem.load (n := 64) mem,post.frame.load (n := 64) save,c.mem.load (n := 64) mem,
      statStack,read_past _ _ _ _ _ (by decide),word64_at]
  · refine (fr.load (n := 64) ?_).trans word
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine ⟨Workspace.input (.inr (.inl ⟨by omega,by omega⟩)),?_⟩
    unfold Scratch Window
    omega
  · rw [mt.regs]
    intro ok
    have ino := (post.success ok).ino
    rw [c.ino] at ino
    have inp : Inside Inputs 0x123fefc 4 := by
      refine ⟨by decide,by decide,?_⟩
      intro p lo hi
      simp only [BitVec.reduceToNat] at lo hi
      exact Workspace.input (.inr (.inl ⟨by omega,by omega⟩))
    rw [mt.mem.load (n := 32) inp]
    exact ino

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles
