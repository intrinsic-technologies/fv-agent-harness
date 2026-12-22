import Kernel.Proofs.PhysicalTx
import Kernel.Proofs.DmaRunPerturb
import Kernel.Proofs.RunServiceRingRule
import Kernel.Proofs.ServiceReplayGuards

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunSecurity
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {I : Invariant} {L : SlotFact} {prof : InterruptProfile}

theorem physicalRingDma (run : InductiveRun I) (live : LiveSlot I L) (rule : RingRule I L prof)
    (device : ∀ {w e sig b k x}, At I w e sig b k x → x.cpu.CPL = 3 →
      RunService.UserBoundary w e sig b k x)
    (p : Refinement.Replays) :
    Kernel.Spec.Guarantees.Ring3DmaReadConfined pin := by
  intro w e sig b hb k i m cov
  have pair : Refinement.Match e sig b := p.matchRun hb
  dsimp only
  rw [pair.stepped cov]
  intro user active backing owed destroy eq
  have ref := pair.covered.mp cov
  have h := atTrace run hb ref
  have r := atRaisedSlot live rule h user active
  have change : DmaChange w e sig b k (steppedWith e sig b k) m := by
    refine ⟨backing,?_,?_,eq⟩
    · intro j rank id f due pub pa inside
      have hj : Kernel.Spec.Execution.CoveredPrefix e sig b (j+1) := cov.mono due.1
      have old := owed j rank id f (pair.owed cov due) (pair.publication hj pub) pa inside
      rw [pair.state cov] at old
      exact old
    · intro cmd due pa inside
      have old := destroy cmd (pair.owedDestroyAt cov due) pa inside
      rw [pair.state cov] at old
      exact old
  have test := r.dma change
  refine ⟨test.gaps (run.safe.boundary hb sig k ref),?_⟩
  intro next
  have succ := pair.covered.mp next
  obtain ⟨t,ht,wr,dev⟩ := r.retirement run h succ
  obtain ⟨u,hu,bus,keep⟩ := test.retire ht
  have mem := perturbed_nic wr.raised eq bus keep
  have oldUser : (traceWith e sig b k).cpu.CPL = 3 :=
    (raised_fields (sig k) (traceWith e sig b k)).2.2.2.2.2.2.1.symm.trans user
  obtain ⟨history,debt,hw⟩ := (device h oldUser).facts
  have arm := DmaRun.rearmed_at hb (run.safe.boundary hb sig) ref
  have guards := DmaRun.perturbed_guards hb arm history debt hw change
  obtain ⟨dma,bar⟩ := DmaRun.config hb sig k
  have agree : Service.Memory (steppedWith e sig b k).nic.cfg u.external.ram m :=
    Service.memory_of_agree dma bar (fun pa hp => (mem pa hp).symm)
  have replay := guards.replay dma agree (e.rxFrames (steppedWith e sig b k).stepNum)
  have right := DmaRun.Replay.step_eq (x := replaceRam (steppedWith e sig b k) m) (e := e)
    replay hu.ram
  obtain ⟨c,d,o,q,left,second,rest⟩ := dma_result ht wr.raised dev.locality eq test (dev.dma change)
  exact ⟨c,d,o,q,(p.step_eq hb succ).trans left,right.trans second,rest⟩

end Kernel.Proofs.Direct.RunSecurity
