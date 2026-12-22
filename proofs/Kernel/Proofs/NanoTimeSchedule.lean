import Kernel.Proofs.NanoTimeEvent
import Kernel.Proofs.SysTransitionSchedule

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.Schedule (cell procTF procTF_nat procTF_inside)
open Direct.ProcessRun (role_inside field_load RoleBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 380000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
variable {model b : PlatformState} {i j k l : Nat} {u : Fin 16} {s : TraceStates}
variable {ip value : Addr} {x y z : View} {J : Addr → UInt8 → Prop}

omit [Kernel.Proofs.NetworkConfig] in
theorem Resumed.reply (h : Resumed s j u ip value z) : SysTransition.Reply u z :=
  ⟨h.pc,h.sp,h.bx,h.r15⟩

theorem Resumed.state (h : Resumed s j u ip value z) (o : SysTransition.Origin s j u ip x) :
    memLoad z.ram (SysTransition.stateCell u) 32 = 1 := by
  rw [SysTransition.state_field]
  have fr : Frame RoleBytes (s j).cpu.external z.ram := h.guards.mono fun _ hp => .inr hp
  exact (fr.load (n := 32) (role_inside u (off := 688) (by decide) (by decide))).trans
    ((field_load (s j) u (off := 688) (by decide)).trans (congrArg UInt32.toBitVec o.runnable))

def retained (u : Fin 16) (p : Addr) :=
  Inputs p ∧ ¬ Window (SysTransition.raxCell u).toNat 8 p

omit [Kernel.Proofs.NetworkConfig] in
theorem retained_guard (u : Fin 16) (p : Addr) (hp : SysTransition.GuardBytes p) :
    retained u p := by
  have out := (hp.outside u).1
  unfold Direct.Schedule.OutsideTF Window at out
  rw [procTF_nat] at out
  refine ⟨hp.input,?_⟩
  rw [SysTransition.rax_nat]
  unfold Window
  omega

structure Stored (s : TraceStates) (j : Nat) (u : Fin 16) (ip : Addr) (z y : View) : Prop where
  schedule : SysTransition.AtSchedule y
  words : ∀ d, d < 22 → WordAt y.ram (cell (procTF u) d)
    (if d = 14 then z.regs[0] else
      SysTransition.trapWord (Direct.SysTransition.savedRegs (s j).cpu ip) d)
  guards : Frame SysTransition.GuardBytes (s j).cpu.external y.ram
  frame : Frame (retained u) z.ram y.ram
  slots : ∀ v, Frame (c6iMetalLayout.slotRange v).contains z.ram y.ram

omit [Kernel.Proofs.NetworkConfig] in
theorem Stored.rax (h : Stored s j u ip z y) :
    WordAt y.ram (procTF u + 112) z.regs[0] :=
  h.words 14 (by decide)

omit [Kernel.Proofs.NetworkConfig] in
theorem Resumed.store (h : Resumed s j u ip value z) (sched : SysTransition.AtSchedule y)
    (mem : y.ram = memStore z.ram (SysTransition.raxCell u) z.regs[0]) :
    Stored s j u ip z y := by
  have ax := SysTransition.rax_nat u
  have fr : Frame (fun p => ¬ Window (SysTransition.raxCell u).toNat 8 p) z.ram y.ram := by
    rw [mem]
    exact Frame.afterWrite _ _ _ (Frame.refl _) (by omega) fun _ hp lo hi => hp ⟨lo,hi⟩
  have keep := fr.mono (Q := retained u) fun _ hp => hp.2
  refine ⟨sched,?_,h.guards.trans (keep.mono (retained_guard u)),keep,?_⟩
  · intro d hd
    rw [mem]
    split
    · subst d
      rw [SysTransition.rax_field]
      exact WordAt.write _ _ _
    · have off : (cell (procTF u) d).toNat = (procTF u).toNat + 8*d :=
        addr_sum _ _ (by rw [procTF_nat]; omega)
      rw [procTF_nat] at off
      exact (h.words d hd).past _ _ (by unfold Separate; omega)
  · intro v
    apply fr.mono
    intro p hp
    have := (UserState.slot_high hp).1
    unfold Window
    omega

theorem Response.schedule (r : Response J w e sig model i j k l u ip x z)
    (o : SysTransition.Origin (traceWith e sig model) j u ip x) :
    Cert 14 z (Stored (traceWith e sig model) j u ip z) := by
  apply (r.resume.reply.nonblocking r.resume.ret (r.resume.state o) r.status.nonblocking).weaken
  exact fun _ post => r.resume.store post.1 post.2

omit [Kernel.Proofs.NetworkConfig] in
theorem Stored.transfer (h : Stored s j u ip z y) (mt : Matches y x)
    (slots : ∀ v, Frame (c6iMetalLayout.slotRange v).contains z.ram x.ram) :
    Stored s j u ip z x := by
  refine ⟨⟨mt.pc.trans h.schedule.pc,by rw [mt.regs,h.schedule.sp],
    by rw [mt.regs,h.schedule.tf],?_⟩,?_,h.guards.trans (mt.mem.mono fun _ hp => hp.input),
    h.frame.trans (mt.mem.mono fun _ hp => hp.1),slots⟩
  · exact (mt.mem.load (by direct_bounds)).trans h.schedule.ret
  · intro d hd
    apply (h.words d hd).frame mt.mem
    exact (((procTF_inside u).sub (8*d) 8 (by omega)).mono (Q := Inputs) fun _ hp => .inl hp).byte

end Kernel.Proofs.Direct.SlotModel.NanoTime.Sys
