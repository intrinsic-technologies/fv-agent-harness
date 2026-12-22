import Kernel.Proofs.ProcessForkChildVisit
import Kernel.Proofs.ProcessSwitchChoiceVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open ProcessView (User Away Call nr pid link)
open ProcessView.Files (Applied)
open ProcessSwitch (ChoiceVisits approachAnswer)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {p q : Fin 16} {j t l : Nat}

theorem ChildVisit.returns (h : ChildVisit w e sig b p q j t l) (choose : ChoiceVisits) :
    ChildReturn (Checked.Execution.traceWith e sig b) p q j l := by
  obtain ⟨cov,stop,ip,issue,m,y,tm,ml,ready,birth,_,words,_,_⟩ := h
  have saved := childSaved (s := Checked.Execution.traceWith e sig b) (j := j) birth words
  obtain ⟨u,ret,k,x,mk,kl,facts,pick,frame,reads⟩ :=
    choose ready.boot cov (approachAnswer ready) saved.state ml stop.user
      (fun d lo hi => stop.away d (Nat.lt_trans tm lo) hi)
      (fun d lo hi => stop.live d (by omega) hi)
  have held : ChildSaved (Checked.Execution.traceWith e sig b) j q x := saved.frame frame
  obtain ⟨regs,ax,clear,last⟩ := held.chosen issue stop (by omega) kl facts pick
  exact ⟨regs,ax,clear,forkCopiedWindow birth (ready.selected.image.focus q) (reads.trans last)⟩

theorem childReturn (choose : ChoiceVisits)
    (boot : Booted pin w e b) (cov : CoveredPrefix e sig b l)
    (called : Call pin (traceWith e sig b) p j) (number : nr (traceWith e sig b) j = 22)
    (app : Applied (traceWith e sig b) j t) (pos : 0 < (traceWith e sig b t).cpu.GPR[0].toInt)
    (run : Transport.procField link (traceWith e sig b t) q link.procStateOff = 1)
    (ax : (pid (traceWith e sig b) t q).toNat = (traceWith e sig b t).cpu.GPR[0].toNat)
    (lt : t < l) (user : User (traceWith e sig b) l q) (away : Away (traceWith e sig b) q t l)
    (same : pid (traceWith e sig b) l q = pid (traceWith e sig b) t q) :
    ChildReturn (traceWith e sig b) p q j l := by
  have visit := childVisit boot cov called number app pos run ax lt user away same
  exact (visit.returns choose).physical (ProcessBoundary.replay boot) cov (Nat.lt_trans app.order lt)

theorem firstForkChild (choose : ChoiceVisits) : FirstForkChild := by
  intro w e sig b p q j t l
  dsimp only
  intro boot cov called number app pos _ run ax lt user away same
  obtain ⟨regs,zero,_,copy⟩ :=
    childReturn choose boot cov called number app pos run ax lt user away same
  exact ⟨regs,zero,copy⟩

end Kernel.Proofs.Direct.ProcessFiles
