import Kernel.Proofs.PrepPciWidth
import Kernel.Proofs.PrepPciStack
import Kernel.Proofs.PrepJoinRestore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.PrepPci

open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.GrubBoot

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

structure Maintained (w : InitialWorld) (l : Loader) (original : Ram) (s : GrubBoot.State) :
    Prop where
  safe : PrepPlan.Safe w l original s
  ctx : PrepNmi.Context false s.cpu
  fixed : PrepJoin.Fixed s.cpu
  upper : ∀ i : Fin 32, 16 ≤ i.val → s.cpu.GPR[i] = 0
  back : Low s.cpu.external

variable {w : InitialWorld} {l : Loader} {original : Ram} {s t : GrubBoot.State}
variable {a : Option AsyncSignal} {q : PaQuery}

omit [Kernel.Proofs.NetworkConfig] in
theorem raised_ram (a : Option AsyncSignal) (s : X86.State Ram) :
    (raiseCpuSignal a s).external = s.external := by
  rcases a with _ | (_ | _) <;> rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem raised_regs (a : Option AsyncSignal) (s : X86.State Ram) :
    (raiseCpuSignal a s).GPR = s.GPR := by
  rcases a with _ | (_ | _) <;> rfl

theorem Maintained.step (h : Maintained w l original s)
    (eq : fixedPart t.cpu = fixedPart (raiseCpuSignal a s.cpu))
    (text : inText t.cpu.RIP) (ram : t.cpu.external = s.cpu.external)
    (fixed : PrepJoin.Fixed t.cpu)
    (regs : ∀ i : Fin 32, 16 ≤ i.val → t.cpu.GPR[i] = s.cpu.GPR[i]) :
    Maintained w l original t := by
  have mem : t.cpu.external = (raiseCpuSignal a s.cpu).external :=
    ram.trans (raised_ram a s.cpu).symm
  have ring : t.cpu.CPL = (raiseCpuSignal a s.cpu).CPL := congrArg (·.CPL) eq
  refine ⟨⟨?_,text,by rw [ram]; exact h.safe.ram⟩,?_,fixed,
    fun i hi => (regs i hi).trans (h.upper i hi), by rw [ram]; exact h.back⟩
  · rw [ring]
    rcases a with _ | (_ | _) <;> exact h.safe.ring
  · apply (h.ctx.raise a).transfer eq _ _ (by simp)
    all_goals rw [mem]; exact Frame.refl _

theorem PaQuery.Result.maintain (out : q.Result a s t) (h : Maintained w l original s) :
    Maintained w l original t := by
  apply h.step out.fixed _ out.ram ((h.fixed.raise a).record out.book)
  · intro i hi
    obtain ⟨r,_,regs⟩ := out.regs
    rw [regs]
    exact answerRegs_other _ _ i (by omega)
  · rw [out.pc]
    cases q <;> unfold inText <;> decide

omit [Kernel.Proofs.NetworkConfig] in
theorem port_fixed {x y : X86.State Ram} {len : Nat} {trace : Events} (h : PrepJoin.Fixed x)
    (book : residue y =
      {record len .pure (fun _ => false) {x with external := ()} with traceEventsRev := trace}) :
    PrepJoin.Fixed y := by
  have kept := h.record (t := {y with traceEventsRev := x.traceEventsRev})
    (len := len) (use := .pure) (f := fun _ => false) (by
      change {residue y with traceEventsRev := x.traceEventsRev} = _
      rw [book]
      rfl)
  exact ⟨kept.eq,kept.vector⟩

theorem Maintained.port (h : Maintained w l original s) {len : Nat} {trace : Events}
    (eq : fixedPart t.cpu = fixedPart (raiseCpuSignal a s.cpu))
    (text : inText t.cpu.RIP) (ram : t.cpu.external = (raiseCpuSignal a s.cpu).external)
    (book : residue t.cpu = {record len .pure (fun _ => false)
      {raiseCpuSignal a s.cpu with external := ()} with traceEventsRev := trace})
    (regs : t.cpu.GPR = (raiseCpuSignal a s.cpu).GPR ∨
      ∃ v, t.cpu.GPR = Vector.set (raiseCpuSignal a s.cpu).GPR 0 v) :
    Maintained w l original t := by
  apply h.step eq text (ram.trans (raised_ram a s.cpu)) (port_fixed (h.fixed.raise a) book)
  intro i hi
  rcases regs with r | ⟨v,r⟩
  · rw [r,raised_regs]
  · rw [r,raised_regs]
    simp only [Fin.getElem_fin,Vector.getElem_set_ne _ _ (show 0 ≠ i.val by omega)]

theorem Maintained.restore (h : Maintained w l original s)
    (safe : PrepPlan.Safe w l original t) (ctx : PrepNmi.Context false t.cpu)
    (back : PrepNmi.Restored false s t) : Maintained w l original t := by
  refine ⟨safe,ctx,⟨PrepJoin.restored_state back h.fixed.eq rfl,
    PrepJoin.resumed_vector back.exactCpu h.fixed.vector⟩,?_,?_⟩
  · rw [back.gpr]
    exact h.upper
  · exact ((Kept.refl 0x123fef0 h.back).afterMatch back.frame ctx.backed).back

end Kernel.Proofs.Direct.PrepPci
