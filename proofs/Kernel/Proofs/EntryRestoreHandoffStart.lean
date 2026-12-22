import Kernel.Proofs.EntryRestoreHandoffMap
import Kernel.Proofs.BorrowFormsChain
import Kernel.Proofs.NicExecStart
import Kernel.Proofs.EntryRestoreRepScheduled

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EntryRestore.Handoff
open X86 X86.Machine X86.Helpers X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.PageTable Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open Rep NicExec
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d : PlatformState} {i j k l : Nat} {x y : View}

omit [Kernel.Proofs.NetworkConfig] in
theorem ip208158 : Site 0x208158 (Form.call 0xa8d) :=
  ⟨Form.call_ok _,Form.call_local _,by decide +kernel,by intro s t; rfl⟩

structure Prepared (x y : View) : Prop where
  pc : y.pc = 0x208bf1
  sp : y.regs[4] = 0x123ffc8
  ax : y.regs[0] = 0
  cx : y.regs[1] = 512
  keep : KeepsRegs [0,1,4] x.regs y.regs
  control : clearStatusFlags y.flags = clearStatusFlags x.flags
  ram : y.ram = memStore x.ram 0x123ffc8 0x20815d#64
  ret : memLoad y.ram 0x123ffc8 64 = 0x20815d

omit [Kernel.Proofs.NetworkConfig] in
theorem prepare (pc : x.pc = 0x208158) (sp : x.regs[4] = 0x123ffd0) :
    GuardCert 3 x (Prepared x) := by
  apply (guardedCall (dest := 0x208bea) (ret := 0x20815d) (stack := 0x123ffc8)
    ip208158 pc (by decide +kernel) rfl (by decide) (by rw [sp]; decide)
    (by direct_guard []) (by decide)).bind (m := 2)
  intro z call
  apply (Borrow.page_start call.pc).weaken
  intro y post
  refine ⟨post.pc,(post.keep 4 (by decide) (by decide)).trans call.sp,post.ax,post.cx,?_,
    post.control.trans (congrArg clearStatusFlags call.flags),post.ram.trans call.ram,?_⟩
  · exact (call.keep.mono (by simp)).trans (post.keep.mono (by simp))
  · rw [post.ram,call.read]

omit [Kernel.Proofs.NetworkConfig] in
theorem stackGuard : Inside Inputs 0x123ffc8 8 := by direct_guard []

structure Before (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (k : Nat) (a : PlatformState) : Prop where
  ready : Live.Ready w e a
  mapped : Mapped a
  clear : ¬ Resume.Pending a
  timing : Wipe.Timing sig i (Resume.Pending b) 3 k
  cur : Wipe.Cursor .page 0 a
  sp : a.cpu.GPR[4] = 0x123ffc8
  ret : memLoad a.cpu.external 0x123ffc8 64 = 0x20815d
  keep : KeepsRegs [0,1,4] b.cpu.GPR a.cpu.GPR
  control : clearStatusFlags a.cpu.RFLAGS = clearStatusFlags b.cpu.RFLAGS
  es : a.cpu.ES = b.cpu.ES
  frame : Frame (Outside w) b.cpu.external a.cpu.external

theorem before (h : Timed w e sig 3 i b (Prepared (view b)) k a)
    (mb : Mapped b) (di : b.cpu.GPR[7] = Wipe.page.linear) :
    Before w e sig i b k a := by
  obtain ⟨y,p,mt,fr⟩ := h.final
  have ctrl := (congrArg clearStatusFlags mt.flags).trans p.control
  have frame : Frame (Outside w) b.cpu.external a.cpu.external := by
    refine Frame.trans ?_ (fr.mono fun _ hp => hp.2)
    rw [p.ram]
    exact Frame.afterWrite _ _ _ (.refl _) (by decide) (fun _ hp lo hi => hp.1 ⟨lo,hi⟩)
  have ma := h.mapped mb ctrl frame
  have regs : a.cpu.GPR = y.regs := mt.regs
  have keep : KeepsRegs [0,1,4] b.cpu.GPR a.cpu.GPR := by rw [regs]; exact p.keep
  refine ⟨h.ready,ma,h.clear (by decide),h.timing,?_,by rw [regs,p.sp],
    (mt.mem.load stackGuard).trans p.ret,keep,ctrl,h.es,frame⟩
  exact ma.cursor .page (mt.pc.trans p.pc) ((keep 7 (by decide) (by decide)).trans di)
    (by rw [regs,p.ax]) (by rw [regs,p.cx]; rfl)

def Retained (w : InitialWorld) (p : Addr) := ¬ Wipe.page.area p ∧ Outside w p

structure Entered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  mapped : Mapped c
  clear : ¬ Resume.Pending c
  timing : Wipe.Timing sig i (Resume.Pending b) 516 j
  pc : c.cpu.RIP = 0x208bfb
  sp : c.cpu.GPR[4] = 0x123ffc8
  di : c.cpu.GPR[7] = Wipe.page.linear
  ret : memLoad c.cpu.external 0x123ffc8 64 = 0x20815d
  keep : KeepsRegs [0,1,4] b.cpu.GPR c.cpu.GPR
  control : clearStatusFlags c.cpu.RFLAGS = clearStatusFlags b.cpu.RFLAGS
  es : c.cpu.ES = b.cpu.ES
  frame : Frame (Retained w) b.cpu.external c.cpu.external
  zero : ∀ p, privatePage.contains p → peek c.cpu.external p = some 0

theorem rewind (pre : Before w e sig i b k a)
    (wipe : Wipe.Post w e sig .page k a l d)
    (last : Timed w e sig 1 l d (Borrow.PageBase (view d)) j c) :
    Entered w e sig i b j c := by
  obtain ⟨exit,time⟩ := wipe
  obtain ⟨y,p,mt,fr⟩ := last.final
  have ctrl := (congrArg clearStatusFlags mt.flags).trans p.control
  have mem : Frame (Resume.StableByte w) d.cpu.external c.cpu.external := by
    rw [p.ram] at fr
    exact fr
  have post := last.mapped (pre.mapped.pageExit exit) ctrl (mem.mono fun _ hp => hp.2)
  have regs : c.cpu.GPR = y.regs := mt.regs
  have di : c.cpu.GPR[7] = Wipe.page.linear := by
    rw [regs,p.di]
    change d.cpu.GPR[7] - 4096 = _
    rw [exit.regs,Wipe.update,Vector.getElem_set_ne _ _ (by decide),Vector.getElem_set_self]
    decide
  have same (u : Nat) (hu : u < 32) (one : u ≠ 1) (seven : u ≠ 7) :
      c.cpu.GPR[u] = a.cpu.GPR[u] := by
    rw [regs,p.keep u hu (by simp [seven])]
    change d.cpu.GPR[u] = _
    rw [exit.regs]
    simp [Wipe.update,Ne.symm one,Ne.symm seven]
  refine ⟨last.ready,post,last.clear (by decide),
    (pre.timing.append time (by decide) pre.clear).append last.timing (by decide) exit.clear,
    mt.pc.trans p.pc,(same 4 (by decide) (by decide) (by decide)).trans pre.sp,di,
    (mt.mem.load stackGuard).trans ?_,?_,ctrl.trans ((congrArg clearStatusFlags exit.flags).trans pre.control),
    last.es.trans (exit.es.trans pre.es),?_,?_⟩
  · rw [p.ram]
    exact (exit.pageInputs.load stackGuard).trans pre.ret
  · intro u hu ok
    by_cases seven : u = 7
    · subst u
      have prior : a.cpu.GPR[7] = Wipe.page.linear := pre.cur.dst
      exact di.trans (prior.symm.trans (pre.keep 7 (by decide) (by decide)))
    · exact (same u hu (by simp at ok; exact ok.2.1) seven).trans (pre.keep u hu ok)
  · exact (pre.frame.mono (fun _ hp => hp.2)).trans
      ((exit.keep.mono (fun _ hp => ⟨hp.1,hp.2.2⟩)).trans (mem.mono fun _ hp => hp.2.2))
  · intro p hp
    rw [mem _ (Wipe.stable (Wipe.page_area p |>.mpr hp) last.ready.cpu.world)]
    exact exit.zeroAt hp

def EntryCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Guarded w e sig k a c o ∨ Wipe.Checked w e sig .page k a c o

end Kernel.Proofs.Direct.EntryRestore.Handoff
