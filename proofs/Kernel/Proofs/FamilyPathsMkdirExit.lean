import Kernel.Proofs.FamilyPathsMkdirNameLoop
import Kernel.Proofs.FamilyPathsMkdirReplay

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Paths
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {m n : Ram} {i : Nat} {x : View} {rs : Regs} {v : Addr}

structure MkdirExit (rs : Regs) (m : Ram) : Prop where
  saved : Saved rs m
  word : memLoad m 0x123ff18 64 = 0x200cae

theorem MkdirExit.frame (h : MkdirExit rs m) (f : Frame (Window 0x123fee8 56) m n) :
    MkdirExit rs n := by
  refine ⟨h.saved.frame (f.mono ?_),(f.load (n := 64) ?_).trans h.word⟩
  · intro p hp
    unfold Window at *
    omega
  · refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact ⟨by omega,by omega⟩

theorem MkdirExit.restore (h : MkdirExit rs m) (pc : x.pc = 0x20462d)
    (sp : x.regs[4] = 0x123fec0) (ax : x.regs[0] = v) (ram : x.ram = m) :
    PhysicalJournal.Cert 8 x (PathReturn rs v m) := by
  subst v m
  exact PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirReturn pc sp h.saved h.word

theorem MkdirExit.finish (h : MkdirExit rs m) (pc : x.pc = 0x2047ae)
    (sp : x.regs[4] = 0x123fec0) (cx : x.regs[1] = v) (ram : x.ram = m) :
    PhysicalJournal.Cert (4+8) x (PathReturn rs (mkdirCode v) m) := by
  refine (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirFinish pc).bind ?_
  rintro y ⟨ip,stack,ax,mem⟩
  exact h.restore ip (stack.trans sp) (ax.trans (congrArg mkdirCode cx)) (mem.trans ram)

theorem mkdirSelected (pc : x.pc = 0x2047ab) :
    PhysicalJournal.Cert 1 x (fun y => y.pc = 0x2047ae ∧ y.regs[4] = x.regs[4] ∧
      y.regs[1] = x.regs[0] ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  jstep (markOther _ _ ip2047ab rfl unchanged rfl) with []
  exact AvoidCert.done ⟨rfl,by simp,by simp,rfl⟩

theorem MkdirNamed.returned (h : MkdirNamed m i x) (ex : MkdirExit rs m) :
    PhysicalJournal.Cert (2+(1+(4+8))) x (PathReturn rs (mkdirCode (bump i)) m) := by
  obtain ⟨pc,ax,sp,zero,mem⟩ := h
  refine (PathsReplay.Direct.SlotModel.FsRun.Paths.mkdirAfterName pc).bind ?_
  rintro y ⟨ip,regs,ram⟩
  refine (mkdirSelected (ip.trans (ite_eq_left zero))).bind ?_
  rintro z ⟨next,stack,cx,store⟩
  rw [regs] at stack cx
  exact ex.finish next (stack.trans sp) (cx.trans ax) (store.trans (ram.trans mem))

end Kernel.Proofs.Direct.SlotModel.FsRun.Paths
