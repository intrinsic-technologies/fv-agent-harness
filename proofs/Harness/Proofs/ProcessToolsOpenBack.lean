import Harness.Proofs.ProcessToolsFirstReturn

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.ProcessView (Next)
open JobChannel.Controller (word)
open ToolsShared ToolsArgs ToolsEffects Harness.Spec.Runtime
open ToolsElf (installCode installFound)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {r : KernelRun} {k n j l : Nat} {p : Fin 16}
  {s t a u b y : CPU} {e : Entry} {fd : Word}

structure Resumed (u b : CPU) : Prop where
  ready : ReadyToStep b
  ip : b.RIP = BitVec.add u.RIP (2#64)
  mem : b.external = u.external
  regs : ∀ d ∈ unchangedRegs, gpr b d = gpr u d

theorem Issued.keptReturn (h : Issued r p j u) (sample : Sample r j p u)
    (kernel : Kernel) (cov : r.Covered (k+n))
    (pv : ToolsView r k n)
    (lo : k ≤ j) (hi : l ≤ k+n) (next : ProcessView.Next r.state p j l)
    (stable : ProcessView.nr r.state j ∈ ProcessTools.ordinaryCalls)
    (noOut : ∀ x, ¬ ProcessView.output (r.state j) p x) :
    ∃ b, Active r l p b ∧ Resumed u b ∧ gpr b 0 = (r.state l).cpu.GPR[0] := by
  obtain ⟨ret,active⟩ := h.resume kernel cov pv lo hi next stable noOut sample
  exact ⟨_,active,⟨active.ready,active.ip.symm.trans (h.returned ret.regs).1,rfl,
    ret.kept sample active.toSample⟩,active.rax.symm⟩

namespace Installer

structure FileFrame (t y : CPU) : Prop where
  diff : Changed t.external y.external Below
  stack : StackWords y.external 0x103feff00 (savedFile t)
  sp : stackPtr y = 0x103feff00
  bp : gpr y 5 = 0x103feff20

structure FileDone (t y : CPU) (ok : Bool) : Prop extends FileFrame t y where
  site : Binary.Site installCode y 0x223f
  flag : gpr y 15 = if ok then 1 else 0

structure FullCall (t y : CPU) (e : Entry) (fd : Word) : Prop extends FileFrame t y where
  site : Binary.Site installCode y 0x2209
  out : gpr y 7 = fd
  contents : gpr y 6 = pcAt e.data
  size : gpr y 2 = word e.size
  close : gpr y 12 = fd
  path : gpr y 14 = pcAt e.addr
  mode : gpr y 3 = word e.mode
  zero : gpr y 15 = 0

theorem OpenTrap.back (h : OpenTrap t a u e) (post : Resumed u b) :
    ∃ y, Path OffGate b y ∧
      ((gpr b 0).msb = true ∧ FileDone t y false ∨
        (gpr b 0).msb = false ∧ FullCall t y e (gpr b 0)) := by
  have entry : Binary.Site installCode b 0x21f2 :=
    ⟨post.ready,by rw [post.ip,h.site.rip]; rfl,h.site.wide,
      CodeIn.of_external_eq post.mem h.site.text⟩
  obtain ⟨x,px,zero,keep⟩ := ToolsElf.afterOpen_traced entry
  have st : ∀ d ∈ ([2,3,4,5,6,7,8,9,10,12,13,14] : List Reg), gpr x d = gpr u d := by
    intro d hd
    have incl : ∀ d ∈ ([2,3,4,5,6,7,8,9,10,12,13,14] : List Reg),
        d ∉ ([15] : List Reg) ∧ d ∈ unchangedRegs := by decide
    obtain ⟨one,two⟩ := incl d hd
    exact (keep d one).trans (post.regs d two)
  have frame : FileFrame t x :=
    ⟨by rw [px.mem,post.mem]; exact h.diff,by rw [px.mem,post.mem]; exact h.stack,
      (st 4 (by decide)).trans h.sp,(st 5 (by decide)).trans h.bp⟩
  by_cases negative : (gpr b 0).msb = true
  · rw [ite_eq_left negative] at px
    exact ⟨x,.late px.route,.inl ⟨negative,frame,px.toSite,zero⟩⟩
  rw [ite_eq_right negative] at px
  obtain ⟨y,py,out,data,size,close,name,same⟩ := ToolsElf.writeInstall_traced px.toSite
  have desc := keep 0 (by decide)
  have frame' : FileFrame t y :=
    ⟨by rw [py.mem]; exact frame.diff,by rw [py.mem]; exact frame.stack,
      (same 4 (by decide)).trans frame.sp,(same 5 (by decide)).trans frame.bp⟩
  exact ⟨y,.late (px.route.join py.route),.inr ⟨Bool.eq_false_iff.mpr negative,frame',
    py.toSite,out.trans desc,data.trans ((st 9 (by decide)).trans h.contents),
    size.trans ((st 8 (by decide)).trans h.size),close.trans desc,
    name.trans ((st 7 (by decide)).trans h.pathArg),
    (same 3 (by decide)).trans ((st 3 (by decide)).trans h.chmod),
    (same 15 (by decide)).trans zero⟩⟩

end Installer
end JobChannel.HTTPS.Agent.ProcessTools
