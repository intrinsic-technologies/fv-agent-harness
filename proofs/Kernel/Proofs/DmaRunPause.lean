import Kernel.Proofs.DmaRunSpan
import Kernel.Proofs.DmaRunPollReady
import Kernel.Proofs.DmaRunPollService
import Kernel.Proofs.RunServiceRuntime

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {i j k : Nat} {o : StepObs} {t : BusCpu}

theorem interrupt_frame (irq : SlotModel.Interruption w e sig k x y o)
    (log : MacLog.Replays e (raiseSignal (sig k) x))
    (step : BusStep e (raiseSignal (sig k) x) t) :
    Frame InputByte x.cpu.external t.external.ram ∧
      ramReadU32 t.external.ram MacLog.flag = ramReadU32 x.cpu.external MacLog.flag := by
  have miss : ∀ p u, (p,u) ∈ storesAt e (raiseSignal (sig k) x) → ¬ (InputByte p ∨ inBSS p) := by
    intro p u mem hp
    cases irq with
    | enter pause =>
      have frame := pause.trip.delivery.stores.mem_iff.mp
        (List.mem_map_of_mem (f := Prod.fst) mem)
      obtain ⟨n,hn,eq⟩ := List.mem_map.mp frame
      have bound := List.mem_range.mp hn
      change BitVec.ofNat 64 (0x1208fd8 + n) = p at eq
      rw [← eq] at hp
      unfold InputByte inBSS at hp
      rw [addr_nat (by omega)] at hp
      omega
    | leave pause =>
      rw [pause.trip.restore.stores] at mem
      contradiction
  obtain ⟨m,ret,frame⟩ := RunService.cpu_frame (D := fun p => InputByte p ∨ inBSS p) log miss
  rw [Option.some.inj (step.ram.symm.trans ret)]
  exact ⟨frame.mono fun _ hp => .inl hp,
    MacLog.flag_frame fun n => frame _ (.inr (MacLog.flag_bss n))⟩

theorem Protected.interrupt (irq : SlotModel.Interruption w e sig k x y o)
    (priv : x.cpu.CPL = 0) (log : MacLog.Replays e (raiseSignal (sig k) x)) :
    Protected e sig k x y o := by
  refine ⟨⟨priv,?_⟩,?_⟩
  · rw [irq.live.quiet.2.2]
    intro _ mem
    contradiction
  · intro t step _ _
    obtain ⟨frame,flag⟩ := interrupt_frame irq log step
    exact ⟨frame,fun down => flag.trans down⟩

def KernelReplay (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (i j : Nat) : Prop :=
  ∀ k, i ≤ k → k < j →
    (traceWith e sig b k).cpu.CPL = 0 ∧ MacLog.Replays e (steppedWith e sig b k)

theorem interruptions (hb : Booted pin w e b)
    (start : traceWith e sig b i = x) (cover : CoveredPrefix e sig b i)
    (path : Span e sig (SlotModel.Interruption w e sig) i x j y)
    (logs : KernelReplay e sig b i j)
    (current : LivePoll x.nic.cfg x.nic.dev x.cpu.external) :
    i ≤ j ∧ Span e sig (fun l c d r =>
      Protected e sig l c d r ∧ KernelCheck e sig l c d r) i x j y ∧
    Frame InputByte x.cpu.external y.cpu.external ∧ LivePoll y.nic.cfg y.nic.dev y.cpu.external := by
  have out := path.fold (fun k z => k ≤ j →
      traceWith e sig b k = z ∧ CoveredPrefix e sig b k ∧ i ≤ k ∧
      Span e sig (fun l c d r => Protected e sig l c d r ∧ KernelCheck e sig l c d r) i x k z ∧
      Frame InputByte x.cpu.external z.cpu.external ∧ LivePoll z.nic.cfg z.nic.dev z.cpu.external)
    (fun _ => ⟨start,cover,Nat.le_refl _,.zero _ _,.refl _,current⟩) (by
      intro k a z obs prev edge irq le
      obtain ⟨atK,cov,ik,span,frame,ready⟩ := prev (Nat.le_of_succ_le le)
      obtain ⟨cov',atZ,_⟩ := edge.actual atK cov
      obtain ⟨priv,log⟩ := logs k ik le
      subst a
      obtain ⟨t,step,_⟩ := retired_iff.mp edge
      let state := traceWith e sig b k
      have dma : state.nic.cfg.dma = c6iMetalLayout.nicDma := by
        unfold state
        rw [RunIngress.trace_cfg]
        exact (entry hb).dma
      have input := (interrupt_frame irq log step).1
      have reg := (RunService.Preserves.interrupt irq log).register
      have cpu := ready.frame input (reg.cpu step.ram)
      obtain ⟨targets,next⟩ := cpu.edge dma edge step.ram irq.live.quiet.2.2
      have checked : KernelCheck e sig k state z obs := by
        refine KernelCheck.of_targets ready.program.admin ready.program.tx reg ?_
        intro u bus
        rw [RunSecurity.bus_unique bus step]
        exact targets
      have after := inputs_edge dma edge step.ram targets
      exact ⟨atZ,cov',Nat.le_succ_of_le ik,span.snoc edge ⟨.interrupt irq priv log,checked⟩,
        frame.trans (input.trans after),next⟩)
  exact (out (Nat.le_refl _)).2.2

end Kernel.Proofs.Direct.DmaRun
