import Kernel.Proofs.EntryRestoreColdCpu
import Kernel.Proofs.KeyWipeBridgeReset
import Kernel.Proofs.UserInstrFull

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Spec.Guarantees.Definitions
open RunGuardCold (ResetAt)
open scoped X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {i : Nat} {o : StepObs} {t : BusCpu} {eff : Effect}

omit [Kernel.Proofs.NetworkConfig] in
theorem WipeCpu.issued (edge : Edge e sig i a c o) (bus : BusStep e (raiseSignal (sig i) a) t)
    (raw : Realizes (input e (raiseSignal (sig i) a)) t eff) : WipeCpu a.cpu c.cpu := by
  obtain ⟨eq,_⟩ := PlatformStepResult.next.inj (bus.retire.symm.trans edge)
  rw [← eq]
  exact (WipeCpu.raise a (sig i)).trans (.fixed raw.fixed)

theorem WipeCpu.flow (edge : Edge e sig i a c o) (h : FlowCert.Tracked w e sig i a c o) :
    WipeCpu a.cpu c.cpu := by
  cases h.evidence with
  | enter trip =>
    refine (WipeCpu.raise a (sig i)).trans ?_
    rw [trip.enter.cpu]
    exact ⟨fun sys => sys.transfer ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | leave trip => exact .quiet (.leave trip)
  | ordinary ready back clear path mt =>
    cases path with
    | @issue _ _ _ pc op site ip guard _ =>
      let y := raiseSignal (sig i) a
      have live := ready.raise (sig i)
      have same := mt
      rw [← view_raise (sig i) a] at same
      have rip : y.cpu.RIP = pc := same.pc.trans ip
      rcases site with reg | store
      · obtain ⟨_,issued⟩ := live.issue clear (rip.symm ▸ reg) (reg.stable same guard).1
        exact .issued edge issued.uniform.1 issued.raw
      · have backed : FlowCert.DmaBacked y.cpu.external := by
          rw [(raised_fields (sig i) a).2.2.2.2.1]
          exact back
        have site' : FlowCert.DmaSite y.cpu.RIP op := rip.symm ▸ store
        obtain ⟨_,u,_,raw⟩ := site'.issue live clear backed (store.stable same guard).1
          (sampleAt (input e y) op.bytes.length y.tsc)
        exact .issued edge u.1 raw

theorem WipeCpu.bar (h : NicBar.Checked w e sig i a c o) : WipeCpu a.cpu c.cpu := by
  rcases h with pause | ⟨_,_,_,ret⟩
  · exact .quiet pause.quiet
  obtain ⟨_,issue,rfl,_⟩ := ret.bus
  exact (WipeCpu.raise a (sig i)).trans (.fixed issue.raw.fixed)

theorem WipeCpu.read (edge : Edge e sig i a c o) (h : NicAdmin.ReadCheck w e sig i a c o) :
    WipeCpu a.cpu c.cpu := by
  rcases h with guarded | guarded | (pause | ⟨_,_,load⟩) | bar
  · exact .quiet guarded.1
  · exact .flow edge guarded.1
  · exact .quiet pause.quiet
  · obtain ⟨_,issue,svc⟩ := load.issued
    exact (WipeCpu.raise a (sig i)).trans (.fixed (issue.fixed svc))
  · exact .bar bar

theorem BeforeReset.cpu (h : BeforeReset w e sig i a c o)
    (he : EnvValid c6iMetalLayout e) (edge : Edge e sig i a c o) : WipeCpu a.cpu c.cpu := by
  rcases h with cold | (quiet | bar) | (read | (flow | bar | quiet)) | ((clear | bar) | read)
  · exact EntryRestore.Handoff.replayCpu he edge cold.replay
  · exact .quiet quiet.1
  · exact .bar bar
  · exact .read edge read
  · exact .flow edge flow.1
  · exact .bar bar
  · exact .quiet quiet.1
  · exact .quiet clear.1
  · exact .bar bar
  · exact .read edge read

theorem resetCpu (hb : Booted pin w e b) (h : ResetAt w e sig b i a) : WipeCpu b.cpu a.cpu :=
  (resetPath h).fold (fun _ x => WipeCpu b.cpu x.cpu) (.refl _)
    (fun _ _ _ _ prev edge step => prev.trans (step.cpu hb.2.1 edge))

theorem WipeCpu.boot (h : WipeCpu b.cpu a.cpu) (hb : Booted pin w e b) :
    UserInstr.Segments a.cpu ∧ UserState.System a.cpu ∧ UserInstr.BusLockOff a.cpu :=
  ⟨(UserInstr.Segments.boot hb).transfer h.ds h.es h.fs h.gs,
    h.system (.boot hb),(UserInstr.BusLockOff.boot hb).transfer h.debugctl⟩

end Kernel.Proofs.Direct.KeyHandoff
