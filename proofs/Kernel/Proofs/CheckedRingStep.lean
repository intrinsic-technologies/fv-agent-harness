import Kernel.Proofs.NetworkConfig
import Kernel.Proofs.PhysicalTx
import Kernel.Proofs.DmaRunInspect
import Kernel.Proofs.Checked.Memory
import Kernel.Proofs.ProcessStores

namespace Kernel.Proofs.Refinement
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Statement
open Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.PinnedKernel
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.DmaRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState} {k : Nat}
  {lm : KernelLinkMap} {w : InitialWorld} {d z : Ena.Device} {i : Ena.Input}
  {ws : List Ena.DmaWrite}

private theorem Match.adminReply (h : Match e sig b) (cov : CoveredPrefix e sig b k)
    (src : Checked.Dma.adminReply lm (Checked.Execution.traceWith e sig b)
      (Checked.Execution.obsWith e sig b) k d z i ws) :
    Dma.adminReply lm (traceWith e sig b) (obsWith e sig b) k d z i ws := by
  rcases src with empty |
    ⟨r,n,lt,issue,offline,head,tail,ready,done,clear,addresses,past,user,cmd,reply⟩
  · exact .inl empty
  unfold Dma.adminReply
  rw [h.state cov]
  refine .inr ⟨r,n,lt,h.destroyCommand (cov.mono lt) issue,offline,head,tail,ready,done,
    clear,addresses,?_,?_,cmd,reply⟩
  · intro t lo hi
    rw [h.obs (cov.mono hi)]
    exact past t lo hi
  · intro t hi
    rw [h.state (cov.mono (Nat.le_of_lt hi)),h.obs (cov.mono hi)]
    exact user t hi

variable [Kernel.Proofs.NetworkConfig]

private theorem Match.txCompletion (h : Match e sig b) (next : CoveredPrefix e sig b (k+1))
    (src : Checked.Dma.txCompletion lm Kernel.Proofs.selectedKernel w (Checked.Execution.traceWith e sig b)
      (Checked.Execution.obsWith e sig b) k d z ws) :
    Dma.txCompletion lm Kernel.Proofs.selectedKernel w (traceWith e sig b) (obsWith e sig b) k d z ws := by
  rcases src with empty |
    ⟨j,p,id,f,r,fenced,pub,jr,rk,issue,offline,count,old,paid,clear,source,addr,tag,fresh,debt⟩
  · exact .inl empty
  have cov := next.mono (Nat.le_succ k)
  unfold Dma.txCompletion
  rw [h.state cov,h.publishedCount cov,h.emittedCount cov,h.obs next]
  refine .inr ⟨j,p,id,f,r,fenced,h.publication (cov.mono (Nat.lt_trans jr rk)) pub,
    jr,rk,h.destroyCommand (cov.mono rk) issue,offline,count,old,paid,clear,?_,addr,tag,?_,?_⟩
  · rcases source with fetched | ⟨owed,frames⟩
    · exact .inl fetched
    · exact .inr ⟨h.owed cov owed,frames⟩
  · intro t lt
    rw [h.obs (cov.mono lt)]
    exact fresh t lt
  · rw [owedTx_eq]
    · exact debt
    · rcases debt with hit | hit <;> simp [hit]

private theorem Replays.stepConfined (p : Replays) (hb : Booted Kernel.Proofs.selectedKernel w e b)
    (next : CoveredPrefix e sig b (k+1))
    (src : Checked.Dma.stepConfined lm Kernel.Proofs.selectedKernel w e sig b k) :
    Dma.stepConfined lm Kernel.Proofs.selectedKernel w e sig b k := by
  have h := p.matchRun (sig := sig) hb
  have cov := next.mono (Nat.le_succ k)
  have hc := h.covered.mp next
  obtain ⟨cfg,m,ret,agree,journal,observed,after,writes,admin,event,tx⟩ := src
  let x := Checked.Execution.steppedWith e sig b k
  have actual : Platform.deviceJournal e x m = Checked.Platform.deviceJournal e x m :=
    (p hb hc ret (other := m) (fun _ _ => rfl)).journal
  have scheduled : scheduledWrites e x = Checked.Platform.scheduledWrites e x :=
    (p hb hc ret (other := x.cpu.external) (fun a ha => (agree a ha).symm)).journal
  unfold Dma.stepConfined
  dsimp only [x] at actual scheduled
  dsimp only
  rw [h.stepped cov,h.state next,h.obs next,scheduled]
  exact ⟨cfg,m,ret,agree,actual.trans journal,observed,after,writes,
    h.adminReply cov admin,event,h.txCompletion next tx⟩

theorem Replays.ringStep (p : Replays)
    (ref : Checked.Ring3StepConfined Kernel.Proofs.selectedKernel awsInterruptProfile) :
    Ring3StepConfined Kernel.Proofs.selectedKernel awsInterruptProfile := by
  intro w e sig b hb k slot next
  have h := p.matchRun (sig := sig) hb
  have cov := next.mono (Nat.le_succ k)
  dsimp only
  intro user active
  have stores := Direct.ProcessStores.stores (i := slot) hb next ⟨user, active⟩
  rw [h.state cov] at user active
  obtain ⟨sys, dma, control⟩ := ref w e sig b hb k slot (h.covered.mp next) user active
  refine ⟨?_, p.stepConfined hb next dma, stores, ?_⟩
  · rw [h.state cov, h.state next]
    exact sys
  · unfold NmiDeliveredAt
    rw [h.state cov, h.state next]
    exact control

end Kernel.Proofs.Refinement
