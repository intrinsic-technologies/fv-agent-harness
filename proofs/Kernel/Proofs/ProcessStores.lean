import Kernel.Proofs.ProcessBoundary

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessStores
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.lazyWhnfCore true

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {j : Nat} {i : Fin 16}

theorem stores (boot : Booted pin w e b) (cov : CoveredPrefix e sig b (j+1))
    (user : ProcessView.User (traceWith e sig b) j i) :
    let x := steppedWith e sig b j
    let c := traceWith e sig b (j+1)
    ∀ p v, (p,v) ∈ storesAt e x → (c6iMetalLayout.slotRange i).contains p ∨
      (c.cpu.CPL = 0 ∧ (TrapFrameBytes c6iMetalLayout p ∨
        (NmiDeliveredAt e sig b j ∧ NmiFrameBytes awsInterruptProfile p))) := by
  intro x c p v hit
  have sim : Refinement.Match e sig b := ProcessBoundary.replay boot
  have pre := cov.mono (Nat.le_succ j)
  obtain ⟨here,src⟩ := ProcessBoundary.visit boot pre user
  have step : UserRun.Step w e sig b j (Checked.Execution.traceWith e sig b j) i :=
    (src.user.cpu.stepCases here src.user.system.tables).elim id
      ((src.decodeStack here).mpr (familyDecode here src))
  rcases step.outcome with gap | ⟨y,o,tr⟩
  · exact (sim.covered.mp cov j (Nat.lt_succ_self _) gap).elim
  obtain ⟨_,atY,obs⟩ := tr.edge.actual here.atIndex here.covered
  subst y o
  obtain ⟨t,ret,eq⟩ := tr.retirement
  have hd : Checked.Execution.traceWith e sig b (j+1) =
      (complete e (raiseSignal (sig j) (Checked.Execution.traceWith e sig b j)) t).1 :=
    congrArg Prod.fst eq
  have hc : c = Checked.Execution.traceWith e sig b (j+1) := sim.state cov
  have cpl : c.cpu.CPL = t.CPL :=
    (congrArg (fun s : PlatformState => s.cpu.CPL) (hc.trans hd)).trans rfl
  have hx : x = raiseSignal (sig j) (Checked.Execution.traceWith e sig b j) :=
    congrArg (raiseSignal (sig j)) (sim.state pre)
  rw [hx] at hit
  rcases ret.precise p v hit with slot | ⟨zero,trap | ⟨⟨free,blocked⟩,nmi⟩⟩
  · exact .inl slot
  · exact .inr ⟨cpl.trans zero,.inl trap⟩
  · refine .inr ⟨cpl.trans zero,.inr ⟨And.intro ?_ ?_,nmi⟩⟩
    · exact (congrArg (fun s : PlatformState => s.cpu.Event_Blocked.NMI_BLOCKED)
        (sim.state pre)).trans free
    · exact (congrArg (fun s : PlatformState => s.cpu.Event_Blocked.NMI_BLOCKED)
        (sim.state cov |>.trans hd)).trans blocked

end Kernel.Proofs.Direct.ProcessStores
