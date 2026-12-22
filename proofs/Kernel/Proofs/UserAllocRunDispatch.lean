import Kernel.Proofs.UserAllocRunPost

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun (field_load role_inside RoleBytes)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Fresh Origin OutsideCall number handler pushed stateCell
  state_field state_nat popSite Route routeBrk routeMunmap call_handler)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Started (s : Fin 16) (nr : Nat) (x y : View) : Prop where
  pc : y.pc = handler nr
  proc : y.regs[7] = Transport.proc KernelLinkMap.pinned s
  sp : y.regs[4] = 0x123ff18
  ret : memLoad y.ram 0x123ff18 64 = 0x200cae
  dispatch : DispatchFrame s y
  first : y.regs[6] = x.regs[7]
  second : y.regs[2] = x.regs[6]
  third : y.regs[1] = x.regs[2]
  extra : nr = 19 → y.regs[8] = x.regs[10] ∧ y.regs[9] = x.regs[8]
  frame : Frame (OutsideCall s) x.ram y.ram

variable {s : Fin 16} {x y z : View} {t : TraceStates} {j nr : Nat} {ip : Addr}

theorem dispatch_frame (f : Fresh s x y) (h : SysTransition.Handler y nr 0x200cae z) :
    Frame (OutsideCall s) x.ram z.ram := by
  rw [h.mem,pushed,f.spAt]
  refine Frame.afterWrite _ _ _ f.frame (by decide) ?_
  intro p hp lo hi
  apply hp.2.1
  change 0x123ff10 ≤ p.toNat at lo
  change p.toNat < 0x123ff10 + 8 at hi
  unfold Window
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem dispatch_context (o : Origin t j s ip x) (f : Fresh s x y)
    (h : SysTransition.Handler y nr 0x200cae z) : DispatchFrame s z := by
  refine ⟨(h.keep 3 (by decide) (by decide)).trans f.bx,
    (h.keep 15 (by decide) (by decide)).trans f.stride,?_,?_⟩
  · rw [h.mem,pushed,f.spAt]
    exact (read_past _ _ _ _ _ (by decide)).trans f.ret.read
  · have role : Frame RoleBytes (t j).cpu.external z.ram :=
      (o.guards.mono fun _ a => .inr a).trans
        ((dispatch_frame f h).mono fun _ a => SysTransition.GuardBytes.outside (.inr a) s)
    rw [state_field]
    exact (role.load (n := 32) (role_inside s (off := 688) (by decide) (by decide))).trans
      ((field_load (t j) s (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))

theorem started (o : Origin t j s ip x) (f : Fresh s x y) (num : number y = bump nr)
    (h : SysTransition.Handler y nr 0x200cae z) : Started s nr x z := by
  obtain ⟨_,a,b,c,d,e⟩ := f.arguments
  obtain ⟨_,a',b',c',more,_⟩ := h.args 0
  have sp := (h.keep 4 (by decide) (by decide)).trans f.spAt
  have ret := h.word
  rw [sp] at ret
  refine ⟨h.pc,(h.keep 7 (by decide) (by decide)).trans f.proc,sp,ret,
    dispatch_context o f h,Eq.trans a' a,Eq.trans b' b,Eq.trans c' c,?_,dispatch_frame f h⟩
  intro eq
  subst nr
  exact ⟨Eq.trans (more num).1 d,Eq.trans (more num).2 e⟩

end Kernel.Proofs.Direct.SlotModel.UserAlloc
