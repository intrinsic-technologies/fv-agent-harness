import Kernel.Proofs.ProcessSetupExitCleanup

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSetup
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.FaultDispatch (ExitStack)
open SlotModel.Schedule (ParkedBytes stateWord)
open NetRun.DenialVisit (PhysicalEntry ServiceVisits)
open RunGuardCold (FaultDecision)
open ProcessSwitch (byUser)
set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 8192
set_option pp.structureInstances false

namespace Exit
theorem faultFrame {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b x y c : PlatformState} {j cost t : Nat}
    (linked : LinkedInodes x.cpu.external)
    (h : FaultDecision w e sig b j x y 0 cost t c) :
    Frame Retained x.cpu.external c.cpu.external := by
  obtain ⟨_,_,u,_,round,_,_,_,last⟩ := h.history
  obtain ⟨_,_,z,pick,_,_,_,_,_,_,fr⟩ := round.history
  obtain ⟨_,_,_,d,_,_,_,a,_,_,_,_,_,_,scan,_,_,_,after,_⟩ := pick.history
  have stack : ExitStack 0x123ff00 := ⟨by decide,by decide⟩
  have mem := after.mem.trans (after.sched.run.frame.mono fun _ hp => .inl hp)
  have head : Frame Retained x.cpu.external d.cpu.external :=
    scan.entry.records.mono fun _ hp => hp.table.records
  have body : Frame Retained d.cpu.external z.cpu.external :=
    orphan (x := d) (y := a) (i := 0) (linked.frame head) stack scan.out mem
  have search : Frame Retained z.cpu.external u.cpu.external := by
    apply fr.mono
    intro p hp
    have := hp.2.1
    exact ⟨hp.input,by unfold Window; omega⟩
  exact ((head.trans body).trans search).trans (last.frame.mono fun _ hp => hp.input)
end Exit

theorem serviceTrap : ServiceTrap := by
  intro w e sig b k j l h trap
  have entry := h.entry
  have src : PhysicalEntry ServiceVisits w e sig b j 0 :=
    ⟨entry.start,entry.src,entry.tr,entry.log,entry.here,entry.before,entry.balance,
      entry.calibrated,entry.pid,⟨entry.prior.1,entry.prior.2.1⟩,
      ⟨entry.current.1,entry.current.2.1⟩⟩
  have queue := (entry.prior.2.2 (.inl entry.src.user.cpu.ready.slot.user.cpl)).1
  obtain ⟨_,_,_,_,plan⟩ := RunGuardCold.PhysicalEntry.trapIngressQueue src trap queue
  obtain ⟨m,d,lo,hi,path,_,exit,pre,bound,prior,files,qD⟩ :=
    byUser plan (fun tick => tick.priv) rfl entry.here.covered h.lt h.user.1
  have cut := src.backedVisit.forgetBacking.cut path
  obtain ⟨_,_,reap⟩ := exit.decisionQueue src pre bound prior files cut qD
  obtain ⟨t,c,lo',hi',_,_,out,hist,_⟩ :=
    byUser reap (fun tick => tick.priv) cut.actual cut.covered hi h.user.1
  have common := out.commons hist src.here src.src src.tr src.log rfl
  have scan := out.waiting src.here src.src src.tr src.log rfl common
  have facts := scan.parkFacts (fun _ no => nomatch no)
  have live := Exit.live h
  have ne : (1 : Fin 16) ≠ 0 := by decide
  have frame : Frame (ParkedBytes 1) (traceWith e sig b j).cpu.external c.cpu.external :=
    (out.survivorFrame ne live).mono fun _ hp => Exit.parked hp
  have ready : stateWord c.cpu.external 1 = 1 :=
    (frame.load (n := 32) (ParkedBytes.state 1)).trans (Exit.ready h)
  refine ⟨t,c,by omega,hi',Exit.initial (Exit.faultFrame (x := traceWith e sig b j) (Exit.start h) out) h.initial,frame,
    .inr (.inr (.inr ⟨_,facts,?_⟩))⟩
  rcases out.choice with ⟨_,absent⟩ | ⟨s,first,choice⟩
  · exact (absent 1 ne live).elim
  have le : s.val ≤ 1 := Nat.le_of_not_gt fun gt => first.2.2 1 gt ne live
  have nz : s.val ≠ 0 := fun z => first.1 (Fin.ext z)
  have eq : s = 1 := Fin.ext (show s.val = 1 by omega)
  subst s
  rcases choice with ⟨blocked,_⟩ | ⟨_,pick⟩
  · rw [ready] at blocked
    contradiction
  exact .inl pick

end Kernel.Proofs.Direct.ProcessSetup
