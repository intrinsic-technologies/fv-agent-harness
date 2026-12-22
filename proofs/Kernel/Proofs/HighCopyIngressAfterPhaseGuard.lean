import Kernel.Proofs.HighCopyIngressAfterPhase
import Kernel.Proofs.SysTransitionReadsMemory
import Kernel.Proofs.SysTransitionTrapGuard

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunSecurity (BusAgree replaceRam)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {o : StepObs} {D : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {pc : Addr} {op : Form}

omit [Kernel.Proofs.NetworkConfig] in
theorem probe_private (p : Addr) (code : List UInt8) (kk bits : Nat) (am : AddrMode)
    (v : BitVec bits) (x : View)
    (off : ∀ i, i < bits/8 → ¬ Kernel.Spec.PageTable.privatePage.contains (p + bump i)) :
    PrivateLocal (NetRun.probe p code kk bits am v) x := by
  intro m fr g
  change IngressFilter.Low x.ram (x.ea am kk) p (bits/8) at g
  have rd := load_private (n := bits) off fr
  refine ⟨?_,fun _ => ?_⟩
  · exact ⟨g.eq,g.bounds,fun i hi => (fr _ (off i hi)) ▸ g.present i hi⟩
  · simp only [NetRun.probe,rd]

theorem trapReadsMemory (wit : HighCert.TrapWitness D J w e sig k b c o x pc op)
    (site : HighCert.Site D pc op)
    (loc : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 (raiseSignal (sig k) b).cpu.CR3 = some v →
      v ≠ 0 → PrivateLocal op (view b)) : ReadsAt e sig k b := by
  intro v act ne t step m same
  have ha := wit.ready.raise (sig k)
  letI : Bindings := bindAt e (raiseSignal (sig k) b)
  have cpu := ha.cpuInput wit.clear
  have rel := wit.same
  rw [← view_raise (sig k) b] at rel
  have loc' : PrivateLocal op (view (raiseSignal (sig k) b)) := by
    rw [view_raise]
    exact loc v act ne
  obtain ⟨g0,_⟩ := site.stable rel wit.guard
  have fr : Frame (fun p => ¬ Kernel.Spec.PageTable.privatePage.contains p)
      (raiseSignal (sig k) b).cpu.external m := fun p hp => same p hp
  obtain ⟨g1,e1⟩ := loc' m fr g0
  let s0 := input e (raiseSignal (sig k) b)
  let alt : Uart.Bus := ⟨m,e.uartStatus (raiseSignal (sig k) b).stepNum,[],[]⟩
  let s := {s0 with external := alt}
  have cpu' := HighCert.Input.alternate cpu alt (fr.mono fun _ hp => low_private hp.low)
  have pc0 : s0.RIP = pc := rel.pc.trans wit.ip
  have code0 : Encoded s0.RIP op.bytes := by
    rw [pc0]
    exact site.bytes
  obtain ⟨allowed,t1,step1,book1,raw1⟩ :=
    site.checked (raiseSignal (sig k) b).tsc rfl s0 cpu ha.vmx code0 g0
  obtain ⟨_,u,step',book',raw'⟩ :=
    site.checked (raiseSignal (sig k) b).tsc rfl s cpu' ha.vmx code0 g1
  have e1' : ∀ smp, op.eval (project s) smp = op.eval (project s0) smp := e1
  rw [e1'] at raw'
  have ht : t = t1 := by
    have h1 := step.symm.trans step1
    injection h1 with h2
    injection h2
  subst ht
  exact ⟨u,step',realizes_agree raw1 raw' (book1.trans book'.symm) allowed same rfl⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition

namespace Kernel.Proofs.Direct.RunIngress
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x c : PlatformState} {k h : Nat} {o : StepObs}

theorem phaseWitness
    (s : SlotModel.NetRun.Sampled w e sig 0x2096b2 (SlotModel.NetRun.Ready.phaseOp h) k x c o) :
    SlotModel.HighCert.TrapWitness (phaseSel h) (fun _ _ => False) w e sig k x c o (view x) 0x2096b2
      (SlotModel.NetRun.Ready.phaseOp h) := by
  have origin : SlotModel.HighCert.Origin (phaseSel h) (fun _ _ => False) (view x) 0x2096b2
      (SlotModel.NetRun.Ready.phaseOp h) :=
    .memory (phaseSite h) (by
      intro q p v mem
      rw [s.none] at mem
      exact (List.not_mem_nil mem).elim)
  exact ⟨s.ready,s.clear,origin,s.ip,.refl _,s.guard,s.bus⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem phaseOffPrivate (h : Nat) (i : Nat) (hi : i < 4) :
    ¬ Kernel.Spec.PageTable.privatePage.contains (bump (RunService.cqBase h) + bump i) := by
  apply SlotModel.SysTransition.low_private
  have dma := FlowCert.Dma.bounds ((SlotModel.NetRun.Ready.operand h).byte i hi)
  exact Nat.lt_of_lt_of_le dma.2 (by decide)

theorem phaseReads
    (s : SlotModel.NetRun.Sampled w e sig 0x2096b2 (SlotModel.NetRun.Ready.phaseOp h) k x c o) :
    SlotModel.SysTransition.ReadsAt e sig k x :=
  SlotModel.SysTransition.trapReadsMemory (phaseWitness s) (phaseSite h)
    (fun _ _ _ => SlotModel.SysTransition.probe_private _ _ _ _ _ _ _ (phaseOffPrivate h))

theorem phaseGuard
    (s : SlotModel.NetRun.Sampled w e sig 0x2096b2 (SlotModel.NetRun.Ready.phaseOp h) k x c o) :
    KeyHandoff.GuardCheck e sig k x c o :=
  SlotModel.SysTransition.trap_guard_at (phaseSecure s) (phaseReads s)

end Kernel.Proofs.Direct.RunIngress
