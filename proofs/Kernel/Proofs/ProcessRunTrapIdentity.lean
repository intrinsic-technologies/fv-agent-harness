import Kernel.Proofs.ProcessRunTrap
import Kernel.Proofs.ProcessRunInherit

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.Direct.Schedule
open Direct.LoaderBoundary (PidBound)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {p c : Fin 16} {x y z : View} {rs : Regs}

theorem ChildTrap.counter (h : ChildTrap p c x y) :
    Frame (Window 0x20d1f4 4) x.ram y.ram := by
  refine h.frame.mono ?_
  intro q hq
  unfold OutsideTF Window
  rw [procTF_nat]
  unfold Window at hq
  omega

theorem ChildTrap.pid (h : ChildTrap p c x y) :
    memLoad y.ram 0x20d1f4 32 = memLoad x.ram 0x20d1f4 32 :=
  h.counter.load ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩

def outsideFields (c : Fin 16) (a : Addr) : Prop :=
  offIdentity c a ∧ ¬Window 0x20d1f4 4 a

theorem ChildFields.frame (h : ChildFields y p c z) :
    Frame (outsideFields c) y.ram z.ram := by
  rw [h.ram]
  refine Frame.trans (m' := allocatedRam y.ram) ?_ ((inherit_frame _ _ _ _).mono fun _ hp => hp.1)
  exact Frame.afterWrite _ _ _ (Frame.refl _) (by decide) fun _ hp lo hi => hp.2 ⟨lo,hi⟩

theorem ChildFields.trap (h : ChildFields y p c z) :
    Frame (Window (procTF c).toNat 176) y.ram z.ram := by
  refine h.frame.mono ?_
  intro q hq
  unfold Window at hq
  rw [procTF_nat] at hq
  unfold outsideFields offIdentity Window
  constructor <;> omega

theorem ChildFields.stack (h : ChildFields y p c z) :
    Frame (Window 0x123fef0 48) y.ram z.ram := by
  refine h.frame.mono ?_
  intro q hq
  unfold Window at hq
  unfold outsideFields offIdentity Window
  constructor <;> omega

structure ChildContext (rs : Regs) (p c : Fin 16) (x z : View) : Prop where
  pc : z.pc = 0x20153c
  sp : z.regs[4] = 0x123fef0
  regs : ForkLocals rs p c z.regs
  saved : ForkSaved rs z.ram
  prepared : Prepared z.ram c (memLoad x.ram 0x20d1f4 32)
  bound : PidBound z.ram
  ppid : memLoad z.ram (fieldAddr c 696) 32 = memLoad x.ram (fieldAddr p 692) 32
  zero : WordAt z.ram (procTF c + 112) 0
  words : ∀ j, j < 22 → j ≠ 14 → WordAt z.ram (cell (procTF c) j)
    (memLoad x.ram (cell (procTF p) j) 64)
  frame : Frame (fun a => OutsideTF (procTF c) a ∧ outsideFields c a) x.ram z.ram

theorem ChildTrap.context (a : ChildTrap p c x y) (b : ChildFields y p c z)
    (sp : x.regs[4] = 0x123fef0) (regs : ForkLocals rs p c x.regs)
    (saved : ForkSaved rs x.ram) : ChildContext rs p c x z := by
  have eq := a.keep.trans b.regs
  have inside : Inside (Window (procTF c).toNat 176) (procTF c) 176 :=
    ⟨(Schedule.procTF_inside c).1,(Schedule.procTF_inside c).2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  refine ⟨b.pc,(eq 4 (by decide) (by decide)).trans sp,regs.keep (eq.mono ?_),
    (a.saved saved).frame b.stack,?_,b.bound,b.ppid.trans ?_,?_,?_,?_⟩
  · simp
  · rw [← a.pid]
    exact b.prepared
  · exact a.roles.load (role_inside p (by decide) (by decide))
  · exact a.zero.frame b.trap (inside.sub 112 8 (by decide)).byte
  · intro j hj ne
    exact (a.words j hj ne).frame b.trap (inside.sub (8*j) 8 (by omega)).byte
  · exact (a.frame.mono fun _ hp => hp.1).trans (b.frame.mono fun _ hp => hp.2)

end Kernel.Proofs.Direct.SlotModel.ProcessRun
