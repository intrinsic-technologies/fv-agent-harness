import Kernel.Proofs.HighCopyAdminStore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit.Reply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc next s dst : Addr} {h n i j : Nat}

structure Head (w : InitialWorld) (e : PlatformEnv) (h : Nat) (b y : PlatformState) :
    Prop extends Step w e h b y where
  pc : y.cpu.RIP = 0x209e9c
  keep : KeepsRegs [0,1,2,7,8] b.cpu.GPR y.cpu.GPR
  ax : y.cpu.GPR[0] = bump (h*64)
  cx : y.cpu.GPR[1] = word h 0 y
  dx : y.cpu.GPR[2] = word h 8 y
  di : y.cpu.GPR[7] = 0x1601000
  tag : y.cpu.GPR[8] = bump h
  frame : Frame (Resume.StableByte w) b.cpu.external y.cpu.external

theorem firstReads (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e b)
    (ans : DmaRun.Answer h b.nic.dev b.cpu.external)
    (poll : DmaRun.PollReady b.nic.cfg b.nic.dev b.cpu.external)
    (ip : b.cpu.RIP = 0x209e7d) (hs : Slot s) (hh : h < 13)
    (bp : b.cpu.GPR[5] = (s-8 : Addr)) (tag : memLoad b.cpu.external (s-56) 64 = bump h) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 6 i b
      (fun _ => Head w e h b) := by
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.Reply.setup
    (x := view b) ip hs hh bp tag
  refine (ordinary he ready ans poll cert ?_).bind (m := 2) ?_
  · rintro a ⟨_,_,_,_,_,ram⟩
    rw [ram]
    exact .refl _
  rintro j x ⟨pre,a,⟨rip,ax,di,idx,keep,ram⟩,mt,fr⟩
  have regs : x.cpu.GPR = a.regs := mt.regs
  have offset : x.cpu.GPR[0] = bump (h*64) := by rw [regs,ax]
  have base : x.cpu.GPR[7] = 0x1601000 := by rw [regs,di]
  refine (read (n := 0) (r := 1) ip209e8c (by decide) rfl (by decide)
    he pre.ready pre.answer pre.poll (mt.pc.trans rip) hh offset base).bind (m := 1) ?_
  intro k y first
  have index : y.cpu.GPR[0] = bump (h*64) :=
    (first.keep 0 (by decide) (by decide)).trans offset
  have src : y.cpu.GPR[7] = 0x1601000 :=
    (first.keep 7 (by decide) (by decide)).trans base
  refine (read (n := 8) (r := 2) ip209e94 (by decide) rfl (by decide)
    he first.ready first.answer first.poll first.pc hh index src).weaken ?_
  intro l z second
  have acq := first.toStep.trans second.toStep
  rw [ram] at fr
  refine ⟨pre.trans acq,second.pc,?_,(second.keep 0 (by decide) (by decide)).trans index,
    ?_,?_,(second.keep 7 (by decide) (by decide)).trans src,?_,
    fr.trans (first.frame.trans second.frame)⟩
  · have old : KeepsRegs [0,7,8] b.cpu.GPR x.cpu.GPR := by rw [regs]; exact keep
    exact (old.mono (by simp)).trans ((first.keep.mono (by simp)).trans
      (second.keep.mono (by simp)))
  · rw [second.keep 1 (by decide) (by decide),acq.word_eq (n := 0) (by decide)]
    exact first.value
  · rw [second.toStep.word_eq (n := 8) (by decide)]
    exact second.value
  · rw [second.keep 8 (by decide) (by decide),first.keep 8 (by decide) (by decide),regs,idx]

structure Progress (w : InitialWorld) (e : PlatformEnv) (dst : Addr) (h : Nat)
    (b : PlatformState) (pc : Addr) (n : Nat) (x : PlatformState) :
    Prop extends Step w e h b x where
  ip : x.cpu.RIP = pc
  keep : KeepsRegs [0,1,2,6,7,8] b.cpu.GPR x.cpu.GPR
  ax : 24 ≤ n → x.cpu.GPR[0] = bump (h*64)
  dx : x.cpu.GPR[2] = word h 8 x
  si : x.cpu.GPR[6] = dst
  di : x.cpu.GPR[7] = 0x1601000
  tag : x.cpu.GPR[8] = bump h
  frame : Frame (Off w dst) b.cpu.external x.cpu.external
  bytes : ∀ j, j < 64 → j < 8 ∨ n ≤ j →
    peek x.cpu.external (dst+bump j) = peek x.cpu.external (bump (slot h)+bump j)

theorem Head.firstStore (head : Head w e h b x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (bp : b.cpu.GPR[5] = (s-8 : Addr))
    (ptr : memLoad b.cpu.external (s-64) 64 = dst) (buf : Buffer dst) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 2 i x
      (fun _ => Progress w e dst h b 0x209ea3 64) := by
  have base := (head.keep 5 (by decide) (by decide)).trans bp
  have loc : Inside (Resume.StableByte w) (s-64) 8 :=
    (stack hs).2.mono fun _ hp => Inputs.stable head.ready.cpu.world hp
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Submit.Reply.pointer
    (x := view x) head.pc hs base ((head.frame.load (n := 64) loc).trans ptr)
  refine (ordinary he head.ready head.answer head.poll cert ?_).bind (m := 1) ?_
  · rintro a ⟨_,_,_,ram⟩
    rw [ram]
    exact .refl _
  rintro j y ⟨pre,a,⟨rip,si,keep,ram⟩,mt,fr⟩
  have regs : y.cpu.GPR = a.regs := mt.regs
  have ptr' : y.cpu.GPR[6] = dst := by rw [regs,si]
  have same : KeepsRegs [6] x.cpu.GPR y.cpu.GPR := by rw [regs]; exact keep
  have cx : y.cpu.GPR[1] = word h 0 y := by
    rw [same 1 (by decide) (by decide),head.cx,pre.word_eq (n := 0) (by decide)]
  refine (store (n := 0) ip209ea0 rfl rfl (by decide) he pre.ready pre.answer pre.poll
    (mt.pc.trans rip) buf ptr' cx).weaken ?_
  intro k z post
  have path := pre.trans post.toStep
  rw [ram] at fr
  refine ⟨head.toStep.trans path,post.pc,?_,?_,?_,?_,?_,?_,
    ((head.frame.trans fr).mono fun _ hp => hp.1).trans post.frame,?_⟩
  · rw [post.regs]
    exact (head.keep.mono (by simp)).trans (same.mono (by simp))
  · intro _
    rw [post.regs,same 0 (by decide) (by decide),head.ax]
  · rw [post.regs,same 2 (by decide) (by decide),head.dx,path.word_eq (n := 8) (by decide)]
  · rw [post.regs,ptr']
  · rw [post.regs,same 7 (by decide) (by decide),head.di]
  · rw [post.regs,same 8 (by decide) (by decide),head.tag]
  · intro j lt done
    exact post.bytes j lt (.inl ⟨Nat.zero_le _,by omega⟩)

end Kernel.Proofs.Direct.NicAdmin.Submit.Reply
