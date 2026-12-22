import Kernel.Proofs.FamilyFilesStatCopy
import Kernel.Proofs.WordCompareOpenSites
import Kernel.Proofs.FsSyscallOpenTick

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (AllowedEntry ResolveInputs Scratch
  stack_ws scratch_store)
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (sameMx)
open Kernel.Proofs.Direct.NetRun.Pid (stamp)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

theorem openCheckF (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) :
    SysTransition.Driver.Framed.Safe.Proof 2 ⟨0x203c70,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x203d4d 0x203c7d) := by
  refine AvoidCert.issue (stamp _ _ Open.ip203c70 rfl sameMx rfl) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside _ (rs[7] + 708) 4
    rw [proc]
    exact ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change SysTransition.Driver.Framed.Safe.Proof 1
      ⟨0x203c77,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc32 (stamp _ _ Open.ip203c77 rfl sameMx rfl)
      0x203d4d 0x203c7d (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

def openStack (rs : Direct.ProcessRun.Regs) (m : Ram) : Ram :=
  memStore (memStore (memStore (memStore (memStore (memStore (memStore m
    0x123ff10 rs[5]) 0x123ff08 rs[15]) 0x123ff00 rs[14]) 0x123fef8 rs[13]) 0x123fef0 rs[12])
    0x123fee8 rs[3]) 0x123fec8 (0x203caf : Addr)

structure OpenCall (rs : Direct.ProcessRun.Regs) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x203f10
  sp : y.regs[4] = 0x123fec8
  bp : y.regs[5] = 0x123ff10
  proc : y.regs[7] = rs[7]
  path : y.regs[6] = rs[6]
  buf : y.regs[2] = 0x629300
  dir : y.regs[1] = 0x123fee0
  ino : y.regs[8] = 0x123fee4
  name : y.regs[9] = 0x629400
  bx : y.regs[3] = rs[2]
  caller : y.regs[14] = rs[7]
  mode : y.regs[15] = rs[1]
  mem : Frame Inputs (openStack rs m) y.ram

set_option maxHeartbeats 1600000 in
theorem openCall (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    SysTransition.Driver.Framed.Safe.Proof 18 ⟨0x203c70,rs,fl,m⟩ (OpenCall rs m) := by
  apply AvoidCert.bind (k := 16) (openCheckF rs fl m i proc)
  rintro _ rfl
  simp only [tested,cap,↓reduceIte]
  slot_avoid_step (stamp _ _ Open.ip203c7d rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ Open.ip203c7e rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ Open.ip203c81 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ Open.ip203c83 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ Open.ip203c85 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ Open.ip203c87 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ Open.ip203c89 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  slot_avoid_step (stamp _ _ Open.ip203c8a rfl sameMx rfl) with
    [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (stamp _ _ Open.ip203c8e rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ Open.ip203c91 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ Open.ip203c94 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ Open.ip203c97 rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ Open.ip203c9b rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ Open.ip203c9f rfl sameMx rfl) with [sp]
  slot_avoid_step (stamp _ _ Open.ip203ca4 rfl sameMx rfl) with
    [sp,Direct.Form.imm32X,Direct.Form.assign]
  refine AvoidCert.call (stamp _ _ Open.ip203caa rfl sameMx rfl) 0x203f10 0x203caf
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact stack_ws _ (by decide) (by decide)
  · exact SysTransition.Driver.Framed.LoaderBoundary.protectedConst
      (by decide) (by decide) (by decide) (by decide) (by decide)
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact Frame.refl _ | rfl | simp

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
