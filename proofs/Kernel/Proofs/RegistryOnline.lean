import Kernel.Proofs.ConsoleRunController

namespace Kernel.Proofs.Registry
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Execution Direct
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
  {b a c : PlatformState} {k i j : Nat} {o : StepObs} {t : BusCpu} {P : Check}

theorem quiet_link (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (live : DmaRun.Hardware a.nic.dev) (idle : DmaRun.BootIdle a.nic.dev)
    (quiet : (complete e a t).2.mmioWrites = [])
    (paid : DmaRun.EventBudget a.nic.dev) (regs : NicBar.AenqRegs a.nic.cfg t.external.ram) :
    let out := complete e a t
    DmaRun.Hardware out.1.nic.dev ∧ DmaRun.BootIdle out.1.nic.dev ∧
      Console.LinkStep a out.1 out.2 := by
  let post := {a with cpu := {a.cpu with external := t.external.ram}}
  obtain ⟨ok,rest,event⟩ :=
    DmaRun.hardware_step (a := post) (t := t) e dma live idle quiet (Frame.refl _) paid regs
  exact ⟨ok,rest,Console.LinkStep.ofEvent event⟩

theorem controller_edge (h : Console.Controller (traceWith e sig b) (obsWith e sig b) k)
    (state : traceWith e sig b k = a) (next : traceWith e sig b (k+1) = c)
    (out : obsWith e sig b k = o) (edge : Edge e sig k a c o)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (quiet : o.mmioWrites = [])
    (register : EgressRun.RegisterStep e sig k a c o) :
    Console.Controller (traceWith e sig b) (obsWith e sig b) (k+1) := by
  have regs := h.aenq
  have paid := h.pending.budget
  rw [state] at regs paid
  have afterRegs := regs.edge edge register
  rw [← next] at afterRegs
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  have current := regs.keep (register.cpu bus.ram)
  have result : DmaRun.Hardware (traceWith e sig b (k+1)).nic.dev ∧
      DmaRun.BootIdle (traceWith e sig b (k+1)).nic.dev ∧
      Console.LinkStep (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) := by
    have live := h.live
    have idle := h.idle
    rw [state] at live idle
    rw [state,next,out]
    generalize sig k = signal at quiet ⊢
    rcases signal with _ | (_ | _)
    all_goals exact quiet_link (a := a) (t := t) (e := e) dma live idle quiet paid current
  obtain ⟨live,idle,tick⟩ := result
  obtain ⟨_,_,_,_,_,_,_,_,_,before,_⟩ := h.live
  have after := live
  obtain ⟨_,_,_,_,_,_,_,_,_,disabled,groups,_⟩ := after
  exact ⟨live,idle,Console.observed_succ h.pending h.observed disabled groups tick,
    h.pending.succ before tick,afterRegs⟩

def sameFlag (m n : Ram) : Prop :=
  ramReadU32 n KernelLinkMap.pinned.nicOnlineFlag =
    ramReadU32 m KernelLinkMap.pinned.nicOnlineFlag

theorem online_through (h : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) i online)
    (state : traceWith e sig b i = a) (cov : CoveredPrefix e sig b i)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma) (path : Span e sig P i a j c)
    (quiet : ∀ k u v r, P k u v r →
      r.mmioWrites = [] ∧ EgressRun.RegisterStep e sig k u v r)
    (flag : sameFlag a.cpu.external c.cpu.external) :
    Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) j online := by
  have final := path.fold (fun k u => CoveredPrefix e sig b k ∧ traceWith e sig b k = u ∧
      u.nic.cfg.dma = c6iMetalLayout.nicDma ∧
      (online = true → Console.Controller (traceWith e sig b) (obsWith e sig b) k))
    ⟨cov,state,dma,h.controller⟩ (by
      rintro k u v r ⟨covered,atK,pinned,live⟩ edge check
      obtain ⟨cov',atV,out⟩ := edge.actual atK covered
      obtain ⟨empty,reg⟩ := quiet k u v r check
      exact ⟨cov',atV,by rw [edge.timing.2.2.1,pinned],
        fun on => controller_edge (live on) atK atV out edge pinned empty reg⟩)
  refine Console.from_controller ?_ final.2.2.2
  rw [final.2.1]
  exact Eq.trans flag (by rw [← state]; exact h.published.1)

end Kernel.Proofs.Registry
