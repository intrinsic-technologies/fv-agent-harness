import Kernel.Proofs.EgressRunCqCpu
import Kernel.Proofs.NicExecFlagPlan
import Kernel.Proofs.NicExecStopBar
import Kernel.Proofs.NicAdminLoadPlan
import Kernel.Proofs.RunServicePosted

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.EgressRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k j : Nat} {o : StepObs} {pc next : Addr} {v : BitVec 32} {off : Nat} {src : NicBar.Source}

theorem CqCpu.quiet (h : NicExec.Quiet w e sig k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) : CqCpu e sig k x := by
  obtain ⟨r,ret,fr⟩ := h.retired
  exact ⟨r,ret,fr.mono fun _ hp => .inl (dma.symm ▸ cq_dma hp)⟩

theorem CqCpu.bar (h : NicBar.Retirement w e sig next off src k x y o)
    (bound : off + 4 ≤ barSize) : CqCpu e sig k x :=
  .dma ⟨_,h.ram,RunService.store_dma _ bound _⟩

theorem CqCpu.flag (h : NicExec.FlagStep w e sig pc v k x y o)
    (dma : x.nic.cfg.dma = c6iMetalLayout.nicDma) : CqCpu e sig k x := by
  rcases h with irq | wr
  · exact .quiet irq.quiet dma
  · refine ⟨_,wr.retired,(NicExec.flagKeep _ _).mono ?_⟩
    intro a hp
    unfold CqBytes Window at hp
    unfold Window
    omega

theorem BootCq.quiet (h : BootCq e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (NicExec.Quiet w e sig) k x j y) : BootCq e sig b j y :=
  h.through hb path fun dma s => ⟨s.noTx,.quiet s dma⟩

theorem BootCq.flag (h : BootCq e sig b k x) (hb : Booted pin w e b)
    (path : Span e sig (NicExec.FlagStep w e sig pc v) k x j y) : BootCq e sig b j y :=
  h.through hb path fun dma s => ⟨s.noTx,.flag s dma⟩

theorem BootCq.bar (h : BootCq e sig b k x) (hb : Booted pin w e b)
    (out : NicBar.Result w e sig next off src k x j y)
    (trigger : off ∈ triggers) (safe : off ≠ Reg.txSqDb) : BootCq e sig b j y := by
  obtain ⟨l,a,r,rfl,path,_,_,edge,ret⟩ := out.last
  have pre := h.quiet hb (path.map (fun _ _ _ _ _ irq => irq.quiet))
  refine pre.edge hb edge ?_ (.bar ret (Service.Shadow.trigger_bound trigger).1)
  unfold QuietTx Tx.txDoorbellWrites
  apply List.filter_eq_nil_iff.mpr
  intro event hit test
  rw [ret.trigger trigger] at hit
  split at hit
  · contradiction
  · rw [List.mem_singleton.mp hit] at test
    exact safe (beq_iff_eq.mp test)

end Kernel.Proofs.Direct.EgressRun
