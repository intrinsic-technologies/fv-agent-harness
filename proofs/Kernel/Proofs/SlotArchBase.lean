import Kernel.Proofs.ProcessRingsStep
import Kernel.Proofs.RoleLoaderSysArchSteps
import Kernel.Proofs.NicAdminMacStrongRows
import Kernel.Proofs.NicBarNetProtected
import Kernel.Proofs.NicBarNetIssue
import Kernel.Proofs.AssemblyVisitInvariant
import Kernel.Proofs.SysTransitionCopyOutEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Schedule
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware SlotMem
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k : Nat}
  {b : PlatformState} {gs : Bool} {v : Addr}

theorem startBaseAudited (based : BasedSegments gs v) (env : EnvValid c6iMetalLayout e)
    (h : SlotModel.Ready w e b) (s : SlotModel.KernelState b) (loc : BaseAt b gs v)
    (ord : UserAccess.OrdinaryData b.cpu) :
    Resume.PlanCost e sig (NetRun.Audited (BaseStep w e sig)) 1 k b
      (fun _ c => BasePost w e gs v b c) := by
  refine NetRun.VisitProof.start_issue_at (P := BaseStep w e sig) (fun p ctl => ⟨StartLog.pause p ctl,.inl p⟩)
    env h s loc.site.encoded.1 ?_ ?_ ?_
  · unfold Registry.PC.skip
    have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  · have site := loc.site
    generalize b.cpu.RIP = ip at site ⊢
    cases site <;> decide
  intro j a ha sa keep data mt mx fr clear
  let z := raiseSignal (sig j) a
  letI : Bindings := bindAt e z
  have hz := ha.raise (sig j)
  have sz := sa.raise (sig j)
  have rz : Matches (view a) (view z) := by
    unfold z
    rw [view_raise]
    exact .refl _
  have mz := mt.trans rz
  have same := data.trans (SlotModel.DataKept.raise a (sig j))
  have atZ := loc.transfer mz
  have svc := atZ.service hz clear
  have p := basePostAny based sz hz clear (ord.transfer same.ds same.es same.fs same.gs) svc
  have cpu := hz.cpuInput clear
  obtain ⟨check,ctl,carry⟩ := setup_control (sig := sig) (k := j) ha clear svc p.ready
    (base_effect cpu gs v).2.2.2.2.1 (by cases gs <;> rfl) (by cases gs <;> rfl)
    (atZ.uniform cpu hz.vmx).1 (atZ.reexec hz clear)
  have setup := Setup.prepend (sig j) p.toSetup keep data mt mx fr
  exact ⟨_,_,svc.exactStep,⟨⟨⟨check,.base ctl (loc.transfer mt)⟩,
    .write ctl (loc.transfer mt).site.encoded.1 (p.mxcsr.trans (raise_mxcsr a (sig j)))⟩,.inr ctl⟩,
    ctl.frame.mono (fun _ hp => (Inputs.stable ha.world (NetRun.BudgetBytes.input hp)).2),
    p.transfer setup same mz.pc,carry⟩

end Kernel.Proofs.Direct.Schedule

namespace Kernel.Proofs.Direct.NetRun.DenialVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open SlotModel.NanoTime.Sys (clockBytes)
open RunGuardCold.SysArch (ArchStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {k : Nat} {o : StepObs}

theorem baseCheck (hw : valid w) (edge : Edge e sig k a c o)
    (t : NetRun.Audited (Schedule.BaseStep w e sig) k a c o) :
    StrongTick w e sig b k a c o ∧ RunService.GuardedCpu w e sig k a c o :=
  ⟨NicAdmin.Mac.strongArch (Or.inr t.logged) edge,
    RunGuardCold.SysArch.ArchStep.guarded (Or.inr t.logged) hw⟩

theorem baseUpdate (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (t : NetRun.Audited (Schedule.BaseStep w e sig) k (traceWith e sig b k)
      (traceWith e sig b (k+1)) (obsWith e sig b k)) :
    GuardedUpdate VisitInvariant w e sig b k := by
  obtain ⟨strong,cpu⟩ := baseCheck (b := b) hb.1 edge t
  obtain ⟨hw,st⟩ := RunGuardCold.SysArch.baseStable t.logged.1
  have pf : Frame PassiveBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external :=
    st.mono fun _ hp => Inputs.stable hw (PassiveBytes.input hp)
  have g := NetRun.start_guard hb rfl edge t.logged.1.1.1.instruction
  have priv := t.logged.1.1.1.toStartCheck.priv
  have roles : Frame ProcessRun.RoleBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := pf.mono fun _ hp => .inl (.inr hp)
  have pid : Frame (Window 0x20d1f4 4) (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := pf.mono fun _ hp => .inr (.inl hp)
  have clock : Frame clockBytes (traceWith e sig b k).cpu.external
      (traceWith e sig b (k+1)).cpu.external := pf.mono fun _ hp => .inr (.inr (.inl hp))
  have rows : SlotModel.SysTransition.NoRowChange (traceWith e sig b k)
      (traceWith e sig b (k+1)) := by
    have fr : Frame BootRows (traceWith e sig b k).cpu.external
        (traceWith e sig b (k+1)).cpu.external :=
      st.mono fun _ hp => Inputs.stable hw (Registry.PC.Journal.kept_input (.inr (rowFileBytes hp)))
    rcases t.logged.1.2 with irq | ctl
    · exact .kernel (.inl irq) fr (.inl irq)
    refine .issue ctl.ready ctl.clear fr ?_
    intro p v mem
    rw [ctl.stores] at mem
    contradiction
  have site : PassiveSite e sig b k :=
    ⟨SlotModel.SysTransition.receiveCopy_of_safe (.inl t.other),
      .inr (.inr ⟨NetRun.kernel_gap priv.1,fun _ => g.1⟩),g.2,
      (pf.mono fun _ hp => hp.elim (fun h => .inr (.inr (.inr (.inl h))))
        (fun h => .inr (.inr (.inr (.inr h))))),rows.actual⟩
  exact ⟨site,fun cal => cal.frame (Nat.le_succ k) clock,fun p => p.frame roles pid,
    VisitInvariant.ordinary hb edge cpu strong.1.2 priv.2 roles pid clock⟩

end Kernel.Proofs.Direct.NetRun.DenialVisit
