import Kernel.Proofs.FsSyscallOpenSuccess
import Kernel.Proofs.FamilyFilesResolveEntry
import Kernel.Proofs.FamilyFilesLeaf
import Kernel.Proofs.FamilyPathsSegments
import Kernel.Proofs.FsSyscallOpenResolve
import Kernel.Proofs.FsSyscallOpenIno
import Kernel.Proofs.FsSyscallOpenTailRun

namespace Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert markOther)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {K : Addr → Prop} {x : View}

theorem openTestA (pc : x.pc = 0x203caf) :
    OtherCert K 2 x (fun y => y.pc = (if x.regs[0] = 0 then 0x203cb8 else 0x203efe) ∧
      y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (markOther _ _ Open.ip203caf rfl unchanged rfl) with []
  refine AvoidCert.jcc32 (markOther _ _ Open.ip203cb2 rfl unchanged rfl) 0x203efe 0x203cb8
    (by decide +kernel) rfl (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨?_,rfl,rfl⟩
  simp only [StatusFlags.ofRFLAGS_store]
  exact openBranch _ _

section
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert Widen)
open Kernel.Proofs.KernelObjects.FdPipe (firstFree procAddr)
open Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles (Scratch)
variable {rs : Direct.ProcessRun.Regs} {m : Ram} {z : View} {p : Fin 16}

theorem restoreA (pc : x.pc = 0x203efe) (sp : x.regs[4] = 0x123fed0) (h : Open.Saved rs x.ram) :
    LeafCert ReleaseAll 8 x (Open.Returned rs x) :=
  (Registry.PC.PhysicalJournal.Checked.SlotModel.FsRun.Open.restore pc sp h).mono widen_kept

structure HeadExit (rs : Direct.ProcessRun.Regs) (z y : View) : Prop where
  pc : y.pc = 0x200cae
  sp : y.regs[4] = 0x123ff20
  bx : y.regs[3] = rs[3]
  r15 : y.regs[15] = rs[15]
  value : y.regs[0] ≠ 0x4000000000000000
  ram : Frame (fun q => ¬ Scratch q) z.ram y.ram

theorem exitA (pc : x.pc = 0x203efe) (sp : x.regs[4] = 0x123fed0) (h : Open.Saved rs x.ram)
    (nb : x.regs[0] ≠ 0x4000000000000000) (fr : Frame (fun q => ¬ Scratch q) z.ram x.ram) :
    LeafCert ReleaseAll 8 x (HeadExit rs z) :=
  (restoreA pc sp h).weaken fun _ ret =>
    ⟨ret.pc,ret.sp,ret.bx,ret.r15,by rw [ret.ax]; exact nb,by rw [ret.ram]; exact fr⟩

theorem allocStores (r : Ram) (bp : Addr) :
    Frame (fun q : Addr => ¬ Window 0x123fec0 16 q) r
      (memStore (memStore r 0x123fec8 (0x203cda#64)) 0x123fec0 bp) := by
  refine Frame.afterWrite _ _ _ (Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_) (by decide) ?_
  · intro q hq lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact hq ⟨by omega,by omega⟩
  · intro q hq lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact hq ⟨by omega,by omega⟩

structure AtSplit (rs : Direct.ProcessRun.Regs) (p : Fin 16) (z y : View) : Prop where
  pc : y.pc = if (memLoad (memStore (memStore z.ram 0x123fec8 (0x203cda#64)) 0x123fec0
      (0x123ff10 : Addr)) 0x123fee4 32).setWidth 64 = 0xffffffff then 0x203d55 else 0x203cf3
  sp : y.regs[4] = 0x123fed0
  bp : y.regs[5] = 0x123ff10
  bx : y.regs[3] = rs[2]
  caller : y.regs[14] = rs[7]
  mode : y.regs[15] = rs[1]
  acc : y.regs[12] = accMode rs[2]
  fd : y.regs[2] = firstFree z.ram (procAddr p) 0 32
  fdOk : (firstFree z.ram (procAddr p) 0 32).msb = false
  ram : y.ram = memStore (memStore z.ram 0x123fec8 (0x203cda#64)) 0x123fec0 (0x123ff10 : Addr)
  ok : z.regs[0] = 0
  idx : y.regs[1] = (memLoad y.ram 0x123fee4 32).setWidth 64

theorem headA (h : OpenResolved rs m z)
    (proc : rs[7] = Transport.proc KernelLinkMap.pinned p) :
    ∃ n, LeafCert ReleaseAll n z (fun y => HeadExit rs z y ∨ AtSplit rs p z y) := by
  have saveFr : ∀ r : Ram, Frame (Window 0x123fee8 56) r
      (memStore (memStore r 0x123fec8 (0x203cda#64)) 0x123fec0 (0x123ff10 : Addr)) := fun r =>
    (allocStores r _).mono fun q hq hit => by unfold Window at hq hit; omega
  have stackFr : ∀ r : Ram, Frame (fun q => ¬ Scratch q) r
      (memStore (memStore r 0x123fec8 (0x203cda#64)) 0x123fec0 (0x123ff10 : Addr)) := fun r =>
    (allocStores r _).mono fun q hq hit => hq (.inl (by unfold Window at hit ⊢; omega))
  by_cases r0 : z.regs[0] = 0
  rotate_left
  · refine ⟨2+8,AvoidCert.bind (n := 2) (k := 8) (openTestA (K := Widen ReleaseAll) h.pc) ?_⟩
    rintro y ⟨yp,yr,ym⟩
    rw [ite_eq_right r0] at yp
    exact (exitA yp (by rw [yr]; exact h.sp) (by rw [ym]; exact h.saved)
      (by rw [yr]; exact h.nonblocking) (by rw [ym]; exact Frame.refl _)).weaken fun _ e => .inl e
  by_cases a3 : (z.regs[3].setWidth 32 &&& 3#32) = 3#32
  · refine ⟨2+(5+8),AvoidCert.bind (n := 2) (k := 5+8) (openTestA (K := Widen ReleaseAll) h.pc) ?_⟩
    rintro y1 ⟨p1,r1,m1⟩
    rw [ite_eq_left r0] at p1
    refine AvoidCert.bind (n := 5) (k := 8) (modeA p1) ?_
    rintro y2 ⟨p2,ax2,_,k2,m2⟩
    rw [r1,ite_eq_left a3] at p2
    exact (exitA p2 (by rw [k2 4 (by decide) (by decide),r1]; exact h.sp)
      (by rw [m2,m1]; exact h.saved) (by rw [ax2]; decide)
      (by rw [m2,m1]; exact Frame.refl _)).weaken fun _ e => .inl e
  have bpz : z.regs[5] = 0x123ff10 := h.bp
  by_cases full : (firstFree z.ram (procAddr p) 0 32).msb
  · refine ⟨2+(5+((10+(WordCompare.Alloc.cost z.ram p 0 32+2))+(2+8))),
      AvoidCert.bind (n := 2) (k := 5+((10+(WordCompare.Alloc.cost z.ram p 0 32+2))+(2+8)))
        (openTestA (K := Widen ReleaseAll) h.pc) ?_⟩
    rintro y1 ⟨p1,r1,m1⟩
    rw [ite_eq_left r0] at p1
    refine AvoidCert.bind (n := 5) (modeA p1) ?_
    rintro y2 ⟨p2,_,_,k2,m2⟩
    rw [r1,ite_eq_right a3] at p2
    have proc2 : y2.regs[14] = Transport.proc KernelLinkMap.pinned p := by
      rw [k2 14 (by decide) (by decide),r1,h.caller,proc]
    have sp2 : y2.regs[4] = 0x123fed0 := by rw [k2 4 (by decide) (by decide),r1]; exact h.sp
    have cost2 : WordCompare.Alloc.cost y2.ram p 0 32 = WordCompare.Alloc.cost z.ram p 0 32 := by
      rw [m2,m1]
    rw [← cost2]
    refine AvoidCert.bind (allocRunA p2 sp2 proc2) ?_
    intro y3 a
    refine AvoidCert.bind (n := 2) (k := 8) (slotTestA a.pc) ?_
    rintro y4 ⟨p4,r4,m4⟩
    have ax3 : y3.regs[0] = firstFree z.ram (procAddr p) 0 32 := by rw [a.ax,m2,m1]
    rw [ax3,ite_eq_left full] at p4
    have bp3 : y2.regs[5] = 0x123ff10 := by rw [k2 5 (by decide) (by decide),r1]; exact bpz
    have ram4 : y4.ram = memStore (memStore z.ram 0x123fec8 (0x203cda#64)) 0x123fec0
        (0x123ff10 : Addr) := by
      rw [m4,a.ram,WordCompare.Alloc.saved,bp3,m2,m1]
    exact (exitA p4 (by rw [r4]; exact a.sp) (by rw [ram4]; exact h.saved.frame (saveFr _))
      (by rw [r4,ax3]; intro e; rw [e] at full; exact absurd full (by decide))
      (by rw [ram4]; exact stackFr _)).weaken fun _ e => .inl e
  · refine ⟨2+(5+((10+(WordCompare.Alloc.cost z.ram p 0 32+2))+(2+5))),
      AvoidCert.bind (n := 2) (k := 5+((10+(WordCompare.Alloc.cost z.ram p 0 32+2))+(2+5)))
        (openTestA (K := Widen ReleaseAll) h.pc) ?_⟩
    rintro y1 ⟨p1,r1,m1⟩
    rw [ite_eq_left r0] at p1
    refine AvoidCert.bind (n := 5) (modeA p1) ?_
    rintro y2 ⟨p2,_,acc2,k2,m2⟩
    rw [r1,ite_eq_right a3] at p2
    have proc2 : y2.regs[14] = Transport.proc KernelLinkMap.pinned p := by
      rw [k2 14 (by decide) (by decide),r1,h.caller,proc]
    have sp2 : y2.regs[4] = 0x123fed0 := by rw [k2 4 (by decide) (by decide),r1]; exact h.sp
    have cost2 : WordCompare.Alloc.cost y2.ram p 0 32 = WordCompare.Alloc.cost z.ram p 0 32 := by
      rw [m2,m1]
    rw [← cost2]
    refine AvoidCert.bind (allocRunA p2 sp2 proc2) ?_
    intro y3 a
    refine AvoidCert.bind (n := 2) (k := 5) (slotTestA a.pc) ?_
    rintro y4 ⟨p4,r4,m4⟩
    have ax3 : y3.regs[0] = firstFree z.ram (procAddr p) 0 32 := by rw [a.ax,m2,m1]
    rw [ax3,ite_eq_right full] at p4
    have bp3 : y2.regs[5] = 0x123ff10 := by rw [k2 5 (by decide) (by decide),r1]; exact bpz
    have k3 := a.regs
    have bp4 : y4.regs[5] = 0x123ff10 := by
      rw [r4,k3 5 (by decide) (by decide)]; exact bp3
    have ram4 : y4.ram = memStore (memStore z.ram 0x123fec8 (0x203cda#64)) 0x123fec0
        (0x123ff10 : Addr) := by
      rw [m4,a.ram,WordCompare.Alloc.saved,bp3,m2,m1]
    refine (inoTestA p4 bp4).weaken ?_
    rintro y5 ⟨p5,d5,c5,k5,m5⟩
    have keep : ∀ j (hj : j < 32), j ≠ 0 → j ≠ 1 → j ≠ 2 → j ≠ 6 → j ≠ 7 → j ≠ 12 →
        y5.regs[j]'hj = z.regs[j]'hj := by
      intro j hj a0 a1 a2 a6 a7 a12
      rw [k5 j hj (by simp; omega),r4,k3 j hj (by simp; omega),k2 j hj (by simp; omega),r1]
    refine .inr ⟨by rw [p5,ram4],?_,?_,?_,?_,?_,?_,?_,by simpa using full,by rw [m5,ram4],r0,by rw [c5,m5]⟩
    · rw [keep 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact h.sp
    · rw [keep 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact h.bp
    · rw [keep 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact h.bx
    · rw [keep 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact h.caller
    · rw [keep 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)]; exact h.mode
    · rw [k5 12 (by decide) (by decide),r4,k3 12 (by decide) (by decide),acc2,r1,h.bx]
    · rw [d5,r4,ax3]

end

section
open Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Proofs.Direct.SlotModel.FsRecovery.Close (ReleaseAll)
open Kernel.Proofs.Direct.NetRun.DenialVisit (LeafCert)
open Kernel.Proofs.Direct.RunGuardCold.Fresh (SegEnd)
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b a : PlatformState}
  {k n : Nat} {Q : View → Prop} {S : Nat → PlatformState → Prop}

end

end Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen
