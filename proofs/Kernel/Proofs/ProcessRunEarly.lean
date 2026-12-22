import Kernel.Proofs.ProcessRunSource
import Kernel.Proofs.SysTransitionSchedule

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessRun
open Direct.Schedule (stackTF)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Reply AtSchedule raxCell)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p c : Fin 16} {x y z : View} {v : Addr} {m n : Ram} {rs : Regs}

structure ForkEntry (p : Fin 16) (x : View) : Prop where
  pc : x.pc = 0x2013f0
  arg : x.regs[7] = entryAddr p
  sp : x.regs[4] = 0x123ff18
  bx : x.regs[3] = stackTF
  r15 : x.regs[15] = Schedule.stride p
  ret : memLoad x.ram 0x123ff18 64 = 0x200cae
  outer : memLoad x.ram 0x123ff48 64 = 0x2070b2
  run : memLoad x.ram (fieldAddr p 688) 32 = 1

structure ForkError (p : Fin 16) (m : Ram) (v : Addr) (y : View) : Prop where
  atSchedule : AtSchedule y
  mem : y.ram = memStore m (raxCell p) v

theorem ForkEntry.reply (h : ForkEntry p x) (r : Denied x.regs x.ram v y)
    (low : v ≠ KernelObjects.Dispatch.kBlock) : Cert 14 y (ForkError p x.ram v) := by
  have reply : Reply p y := ⟨r.pc,r.sp,(r.keep 3 (by decide) (by decide)).trans h.bx,
    (r.keep 15 (by decide) (by decide)).trans h.r15⟩
  refine (reply.nonblocking (by rw [r.memory]; exact h.outer)
    (by rw [r.memory,SysTransition.state_field]; exact h.run) (by rw [r.value]; exact low)).weaken ?_
  rintro z ⟨sch,eq⟩
  exact ⟨sch,by rw [eq,r.memory,r.value]⟩

theorem ForkEntry.search (h : ForkEntry p x) (can : memLoad x.ram (fieldAddr p 712) 32 ≠ 0)
    (space : ¬pidFull x.ram) :
    Cert (15 + (scanCost (forkStack x.regs x.ram) 13 0 + 2)) x
      (ForkAtTarget x.regs x.ram p) := by
  apply Cert.atPc h.pc
  exact fork_to_target x.regs x.flags x.ram p h.arg can h.sp h.ret space

theorem ForkEntry.exhausted (h : ForkEntry p x) (t : ForkAtTarget x.regs x.ram p y)
    (pc : y.pc = 0x2015cb) :
    Cert 20 y (ForkError p (forkStack x.regs x.ram) 0xfffffffffffffff5) := by
  apply Cert.bind (m := 14) (t.exhausted pc)
  intro u r
  have reply : Reply p u := ⟨r.pc,r.sp,r.bx.trans h.bx,r.r15.trans h.r15⟩
  have st : memLoad u.ram 0x123ff48 64 = 0x2070b2 := by
    rw [r.ram]
    refine ((fork_stack_frame x.regs x.ram).load ?_).trans h.outer
    exact ⟨by decide,by decide,fun _ lo _ => by change 0x123ff48 ≤ _ at lo; unfold Window; omega⟩
  have run : memLoad u.ram (SysTransition.stateCell p) 32 = 1 := by
    rw [r.ram,SysTransition.state_field]
    exact ((source_roles (source_stack p x.regs x.ram)).load
      (role_inside p (by decide) (by decide))).trans h.run
  refine (reply.nonblocking st run (by rw [r.ax]; decide)).weaken ?_
  rintro z ⟨sch,eq⟩
  exact ⟨sch,by rw [eq,r.ram,r.ax]⟩

theorem ForkError.roles (h : ForkError p m v y) : Frame RoleBytes m y.ram := by
  have addr := SysTransition.rax_nat p
  rw [h.mem]
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  rintro q ⟨i,w⟩ lo hi
  unfold Window at w
  by_cases same : i.val = p.val <;> omega

theorem ForkError.tables (h : ForkError p m v y) : Frame BootPT.area m y.ram := by
  have addr := SysTransition.rax_nat p
  rw [h.mem]
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by omega) ?_
  intro q hq lo hi
  unfold BootPT.area at hq
  omega

theorem ForkError.actual (h : ForkError p m v y) (mt : Direct.Matches y z) :
    AtSchedule z ∧ memLoad z.ram (raxCell p) 64 = v ∧ Frame RoleBytes m z.ram := by
  have a := h.atSchedule
  refine ⟨⟨mt.pc.trans a.pc,by rw [mt.regs,a.sp],by rw [mt.regs,a.tf],
    (mt.mem.load (by direct_bounds)).trans a.ret⟩,?_,h.roles.trans (mt.mem.mono ?_)⟩
  · refine (mt.mem.load ((SysTransition.rax_inside p).mono fun _ b => b.input)).trans ?_
    rw [h.mem,word64_at]
  · intro q role
    have := role_workspace role
    grind [Inputs]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
