import Kernel.Proofs.NicExecStart
import Kernel.Proofs.NicBarLive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {x y z : View} {m n : Ram} {r s : Regs} {a : Addr}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {i : Nat} {b c : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem Saved.caller (saved : Saved s m) (eq : KeepsRegs [4] r s) : Saved r m :=
  ⟨saved.bx.trans (eq 3 (by decide) (by decide)),
    saved.r12.trans (eq 12 (by decide) (by decide)),
    saved.r13.trans (eq 13 (by decide) (by decide)),
    saved.r14.trans (eq 14 (by decide) (by decide)),
    saved.r15.trans (eq 15 (by decide) (by decide)),
    saved.bp.trans (eq 5 (by decide) (by decide)),saved.ret⟩

def OffSetup (p : Addr) := ¬ Window 0x123ffa8 56 p ∧ ¬ Window 0x62a9dc 4 p

structure Setup (r : Regs) (y : View) : Prop where
  sp : y.regs[4] = 0x123fe90
  bp : y.regs[5] = 0x123ffd0
  base : y.regs[14] = 0xa8000040
  saved : Saved r y.ram
  unposted : Unposted y.ram
  result : memLoad y.ram 0x62a9dc 32 = 1

omit [Kernel.Proofs.NetworkConfig] in
theorem Setup.transfer (h : Setup r x) (regs : y.regs = x.regs) (mem : Frame Inputs x.ram y.ram) :
    Setup r y := by
  have mt : Matches x {y with pc := x.pc,flags := x.flags} := ⟨rfl,regs,rfl,mem⟩
  have saved := h.saved.matchView mt
  have unposted := h.unposted.matchView mt
  exact ⟨by rw [regs,h.sp],by rw [regs,h.bp],by rw [regs,h.base],saved,
    unposted,(mem.load (a := 0x62a9dc) (n := 32) (by direct_guard [])).trans h.result⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem prologue (pc : x.pc = 0x20802d) (sp : x.regs[4] = 0x123ffe0) (h : Fresh x.ram) :
    GuardCert 13 x (fun y => y.pc = 0x208cbe ∧ Setup x.regs y ∧ Frame OffSetup x.ram y.ram) := by
  apply (guardNic pc sp).bind (m := 12)
  intro u call
  have fresh := h.called call
  apply (firstBoot call.pc fresh).bind (m := 10)
  rintro _ rfl
  let v : View := ⟨0x208c9a,u.regs,(cmpSpec 0#32 0).store u.flags,u.ram⟩
  apply (guardSave (x := v) rfl call.sp call.read).bind (m := 3)
  intro t saved
  apply (guardAllocate saved.pc saved.sp saved.bp).weaken
  intro z out
  refine ⟨out.pc,⟨out.sp,out.bp,out.base,(out.saved saved.saved).caller call.keep,?_,out.result⟩,?_⟩
  · rw [out.ram]
    exact (Fresh.pushed (x := v) fresh saved).unposted.start
  · have first : Frame OffSetup x.ram u.ram := by
      rw [call.ram]
      exact Frame.afterWrite _ _ _ (.refl _) (by decide) (by
        intro p hp lo hi
        unfold OffSetup Window at hp
        simp only [BitVec.reduceToNat] at lo hi
        omega)
    have second : Frame OffSetup u.ram t.ram := by
      rw [saved.ram]
      apply (pushed_frame v).mono
      intro p hp
      unfold OffSetup Window at hp
      unfold Window
      omega
    exact (first.trans second).trans (out.frame.mono fun _ hp => hp.2)

structure Start (w : InitialWorld) (e : PlatformEnv) (b : PlatformState) : Prop where
  live : Live.Ready w e b
  cold : Service.Cold w b
  root : b.cpu.CR3 = 0x1a00000
  boot : BootPT.Ready b.cpu.external
  slots : UcWalk.Slots b.cpu.external
  backed : FlowCert.DmaBacked b.cpu.external
  pc : b.cpu.RIP = 0x20802d
  sp : b.cpu.GPR[4] = 0x123ffe0
  bp : b.cpu.GPR[5] = 0x123fff0
  fresh : Fresh b.cpu.external

theorem Start.ofBoot (hb : Booted pin w e b) (live : Live.Ready w e c)
    (cold : Service.Cold w c) (root : c.cpu.CR3 = 0x1a00000) (boot : BootPT.Ready c.cpu.external)
    (slots : UcWalk.Slots c.cpu.external) (backed : FlowCert.DmaBacked c.cpu.external)
    (pc : c.cpu.RIP = 0x20802d) (sp : c.cpu.GPR[4] = 0x123ffe0) (bp : c.cpu.GPR[5] = 0x123fff0)
    (kept : Frame (Window 0x62a9c0 48) b.cpu.external c.cpu.external) :
    Start w e c :=
  ⟨live,cold,root,boot,slots,backed,pc,sp,bp,(Fresh.boot hb).frame kept⟩

structure BeforeBar (w : InitialWorld) (e : PlatformEnv) (b c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  cold : Service.Cold w c
  pc : c.cpu.RIP = 0x208cbe
  setup : Setup b.cpu.GPR (view c)
  frame : Frame (fun p => Resume.StableByte w p ∧ OffSetup p) b.cpu.external c.cpu.external

end Kernel.Proofs.Direct.NicExec
