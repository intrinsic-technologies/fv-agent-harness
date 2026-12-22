import Kernel.Proofs.NicAdminLoadPlan
import Kernel.Proofs.NicExecPreserve
import Kernel.Proofs.NicBarSlotLive
import Kernel.Proofs.FlowCertGuardFollow

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j : Nat}
  {b c : PlatformState} {o : StepObs} {pc : Addr} {op : Form}

theorem flow_cpu (edge : Edge e sig i b c o) (h : FlowCert.Tracked w e sig i b c o) :
    c.cpu.CR3 = b.cpu.CR3 ∧ c.cpu.CPL = 0 := by
  have root := (raised_fields (sig i) b).2.2.2.2.2.2.2.1
  cases h.evidence with
  | enter trip =>
    rw [trip.enter.cpu]
    exact ⟨root,trip.raised.core.priv⟩
  | leave trip =>
    refine ⟨?_,trip.boundary.core.priv⟩
    rw [trip.leave.cpu]
    exact root
  | ordinary ready back clear cert mt =>
    let a := raiseSignal (sig i) b
    have pre := ready.raise (sig i)
    have eq := view_raise (sig i) b
    cases cert with
    | @issue _ _ _ pc op which ip g _ =>
      have rip : a.cpu.RIP = pc := (congrArg View.pc eq).trans (mt.pc.trans ip)
      have guard : op.guard (view a) := eq.symm ▸
        (which.elim (fun site => (site.stable mt g).1) (fun site => (site.stable mt g).1))
      have bk : FlowCert.DmaBacked a.cpu.external := by
        rw [show a.cpu.external = b.cpu.external from (raised_fields (sig i) b).2.2.2.2.1]
        exact back
      obtain ⟨_,issued⟩ := FlowCert.ordinaryStep (op := op) pre bk clear (rip.symm ▸ which) guard
      obtain ⟨rfl,_⟩ := PlatformStepResult.next.inj (edge.symm.trans issued.step.retire)
      exact ⟨Eq.trans (congrArg (·.CR3) issued.raw.fixed) root,
        Eq.trans (congrArg (·.CPL) issued.raw.fixed) pre.cpu.core.priv⟩

theorem load_cpu (h : LoadCheck w e sig i b c o) : c.cpu.CR3 = b.cpu.CR3 ∧ c.cpu.CPL = 0 := by
  rcases h with irq | ⟨_,_,wit⟩
  · exact ⟨irq.quiet.cr3,irq.quiet.nextRing⟩
  · obtain ⟨_,issue,svc⟩ := wit.issued
    exact ⟨Eq.trans (congrArg (·.CR3) (issue.fixed svc)) (raised_fields (sig i) b).2.2.2.2.2.2.2.1,
      wit.after.cpu.core.priv⟩

theorem ready_flow (pre : NicBar.Ready w e b) (post : Live.Ready w e c)
    (path : Span e sig (FlowCert.Tracked w e sig) i b j c)
    (back : FlowCert.DmaBacked c.cpu.external)
    (fr : Frame BootPT.area b.cpu.external c.cpu.external) : NicBar.Ready w e c := by
  have root := path.fold (fun _ a => a.cpu.CR3 = 0x1a00000) pre.root
    (fun _ _ _ _ prev edge h => (flow_cpu edge h).1.trans prev)
  exact ⟨post,root,pre.boot.frame fr,pre.slots.frame fr,
    pre.backed.through pre.cpu.world path (fun _ _ _ _ h => h.live),back⟩

theorem ready_quiet (pre : NicBar.Ready w e b) (post : Live.Ready w e c)
    (path : Span e sig (NicExec.Quiet w e sig) i b j c)
    (fr : Frame BootPT.area b.cpu.external c.cpu.external) : NicBar.Ready w e c :=
  ⟨post,(NicExec.cr3Through path).trans pre.root,pre.boot.frame fr,pre.slots.frame fr,
    pre.backed.through pre.cpu.world path (fun _ _ _ _ h => h.tracked),
    NicExec.dmaThrough path pre.dma pre.dmaBacked⟩

theorem ready_load (pre : NicBar.Ready w e b) (out : LoadResult w e sig pc op i b j c) :
    NicBar.Ready w e c := by
  obtain ⟨k,a,o,rfl,path,_,_,wit⟩ := out.last
  have span : Span e sig (LoadCheck w e sig) i b (k+1) c :=
    (path.map (Q := LoadCheck w e sig) (fun _ _ _ _ _ irq => Or.inl irq)).snoc wit.edge (.inr ⟨pc,op,wit⟩)
  have root := span.fold (fun _ x => x.cpu.CR3 = 0x1a00000) pre.root
    (fun _ _ _ _ prev _ h => (load_cpu h).1.trans prev)
  have fr : Frame BootPT.area b.cpu.external c.cpu.external :=
    out.frame.mono fun _ hp => Inputs.stable pre.cpu.world (Direct.Inputs.tables hp)
  exact ⟨out.ready,root,pre.boot.frame fr,pre.slots.frame fr,
    pre.backed.through pre.cpu.world span (fun _ _ _ _ h => loadTracked h),out.backed⟩

end Kernel.Proofs.Direct.NicAdmin
