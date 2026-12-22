import Kernel.Proofs.PrepCopyRoleArgs

namespace Kernel.Proofs.Direct.PrepCopy
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
open PrepMemory (source source_eq moveRoles)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def roleCost (w : InitialWorld) (l : Loader) : Nat :=
  3 + ((1 + moveCost 0x900000 (source l 0) w.elfService.size) +
    (4 + ((1 + moveCost 0xb00000 (source l 1) w.elfTools.size) +
      (4 + (1 + moveCost 0xd00000 (source l 3) w.elfController.size)))))

structure RolePost (w : InitialWorld) (l : Loader) (x y : View) : Prop where
  pc : y.pc = 0x20aca3
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  serviceLen : y.regs[15] = bump w.elfService.size
  toolsLen : y.regs[13] = bump w.elfTools.size
  controllerLen : y.regs[14] = bump w.elfController.size
  regs : KeepsRegs [0,1,2,6,7,13,14] x.regs y.regs
  frame : Frame (fun p => ¬ Window 0x123fee0 16 p) (moveRoles l w x.ram) y.ram
  present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome
  bank : Backed y.ram ⟨0x100000,0x3ff00000⟩

structure RoleProgress (x : View) (m : Ram) (y : View) : Prop where
  regs : KeepsRegs [0,1,2,6,7,13,14] x.regs y.regs
  frame : Frame (fun p => ¬ Window 0x123fee0 16 p) m y.ram
  present : ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome
  stack : Frame (Window 0x123fef0 0x110) x.ram y.ram

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y z u : View}
  {m a : Ram} {pc ret d b r13 r14 : Addr} {n : Nat}

theorem RoleProgress.start (x : View) : RoleProgress x x.ram x :=
  ⟨.refl _ _,.refl _,fun _ hp => hp,.refl _⟩

theorem RoleProgress.bank (h : RoleProgress x m y) (init : RoleInput w l x) :
    Backed y.ram ⟨0x100000,0x3ff00000⟩ := fun p hp => h.present p (init.bank p hp)

theorem RoleProgress.load (h : RoleProgress x m y) (b : Addr) (n : Nat)
    (lo : 0x123fef0 ≤ b.toNat) (hi : b.toNat+n/8 ≤ 0x1240000) :
    memLoad y.ram b n = memLoad x.ram b n := by
  apply h.stack.load
  refine ⟨by omega,by omega,?_⟩
  intro p hp hq
  unfold Window
  omega

theorem RoleProgress.advance (h : RoleProgress x m y)
    (src : Source b n) (dest : Target d d n)
    (arg : RoleArgs y pc d b n r13 r14 z) (out : CallPost ret d d b n z u) :
    RoleProgress x (ramWriteBytes m d (ramReadBytes m b n)) u := by
  have before : Frame (fun p => ¬ Window 0x123fee0 16 p) m z.ram := by
    rw [arg.ram]; exact h.frame
  refine ⟨?_,out.snapshot_frame ?_ (before.mono fun _ hp => hp.1) (fun _ hp => hp),?_,?_⟩
  · refine (h.regs.trans (arg.regs.mono ?_)).trans (out.regs.mono ?_)
    all_goals simp <;> omega
  · apply before.mono
    intro p hp scratch
    have sep := src.stack.2.2
    change 0x123fee0+16 ≤ b.toNat ∨ b.toNat+n ≤ 0x123fee0 at sep
    unfold Window at hp scratch
    omega
  · intro p hp
    apply out.present
    rw [arg.ram]
    exact h.present p hp
  · apply h.stack.trans
    rw [← arg.ram]
    apply out.frame.mono
    intro p hp
    have := dest.bound
    unfold Window at hp ⊢
    omega

theorem roles (hw : valid w) (h : l.Valid w e a) (start : RoleInput w l x) :
    PrepCert.Cert w l (roleCost w l) x (RolePost w l x) := by
  have s : LoaderSpan.Module l w a 0 (source l 0) w.elfService := by
    obtain ⟨_,file⟩ := LoaderSpan.service h
    rw [source_eq file]; exact file
  have t : LoaderSpan.Module l w a 1 (source l 1) w.elfTools := by
    obtain ⟨_,file⟩ := LoaderSpan.tools h
    rw [source_eq file]; exact file
  have c : LoaderSpan.Module l w a 3 (source l 3) w.elfController := by
    obtain ⟨_,file⟩ := LoaderSpan.controller h
    rw [source_eq file]; exact file
  unfold roleCost
  refine (serviceArgs hw start (.of_module s)).bind fun _ arg1 => ?_
  refine (callService hw s arg1.args).bind fun y1 out1 => ?_
  have h1 := (RoleProgress.start x).advance (.of_module s) (service_target hw) arg1 out1
  have ptr1 := (out1.regs 14 (by decide) (by decide)).trans (arg1.fourteen.trans start.toolsSrc)
  have len1 := (h1.load 0x123ff98 64 (by decide) (by decide)).trans start.toolsLen
  refine (toolsArgs hw (h1.bank start) out1.pc out1.sp
    ((h1.regs 5 (by decide) (by decide)).trans start.bp) ptr1 len1 (.of_module t)).bind fun _ arg2 => ?_
  refine (callTools hw t arg2.args).bind fun y2 out2 => ?_
  have h2 := h1.advance (.of_module t) (tools_target hw) arg2 out2
  have ptr2 := (h2.load 0x123ffb8 64 (by decide) (by decide)).trans start.controllerSrc
  have len2 : (memLoad y2.ram 0x123ff8c 32).setWidth 64 = bump w.elfController.size := by
    rw [h2.load _ _ (by decide) (by decide)]
    exact start.controllerLen
  refine (controllerArgs hw (h2.bank start) out2.pc out2.sp
    ((h2.regs 5 (by decide) (by decide)).trans start.bp) ptr2 len2 (.of_module c)).bind fun _ arg3 => ?_
  refine (callController hw c arg3.args).weaken fun _ out3 => ?_
  have h3 := h2.advance (.of_module c) (controller_target hw) arg3 out3
  have tools := (out2.regs 13 (by decide) (by decide)).trans arg2.thirteen
  exact ⟨out3.pc,out3.sp,(h3.regs 5 (by decide) (by decide)).trans start.bp,
    (h3.regs 15 (by decide) (by decide)).trans start.serviceLen,
    (out3.regs 13 (by decide) (by decide)).trans (arg3.thirteen.trans tools),
    (out3.regs 14 (by decide) (by decide)).trans arg3.fourteen,
    h3.regs,h3.frame,h3.present,h3.bank start⟩

end Kernel.Proofs.Direct.PrepCopy
