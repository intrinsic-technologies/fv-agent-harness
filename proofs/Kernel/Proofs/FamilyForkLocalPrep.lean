import Kernel.Proofs.FamilyForkLocalScan
import Kernel.Proofs.FamilyForkSaveRx
import Kernel.Proofs.FamilyForkSuccessReady
import Kernel.Proofs.FamilyForkPrepPark

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

section PrepL
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b d : PlatformState}
  {s : TraceStates} {j l : Nat} {p : Fin 16} {rs : Regs} {y : View}

def PrepL (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (p : Fin 16) : Check :=
  fun t a c o => LStep w e sig t a c o ∨
    Direct.Schedule.Family.Ctl (Direct.Schedule.Family.Rx (Direct.Schedule.Family.SaveP w e sig p))
      t a c o

theorem PrepL.forget {t : Nat} {a c : PlatformState} {o : StepObs}
    (h : PrepL w e sig p t a c o) : PrepP w e sig p t a c o :=
  h.imp LStep.fstep fun g => ⟨g.1.1,g.2⟩

theorem prepParkTypedL (he : EnvValid c6iMetalLayout e) (sel : Selected w e p d)
    (dma : FlowCert.DmaBacked d.cpu.external) (ok : FxState.ValidMXCSR d.cpu.MXCSR)
    (target : ForkAtTarget rs (s j).cpu.external p y) (miss : y.pc ≠ 0x2015cb)
    (mt : Direct.Matches y (view d)) (roles : Roles s j) (live : Transport.live lm (s j) p)
    (can : memLoad (s j).cpu.external (fieldAddr p 712) 32 ≠ 0)
    (res : ForkResources p (s j).cpu.external) (valid : FxState.ValidSlot (s j).cpu.external p) :
    ∃ n, 10 ≤ n ∧ Resume.PlanCost e sig (PrepL w e sig p) n l d (fun t f =>
      l+n ≤ t ∧ PrepDoneP w e sig rs (s j).cpu.external p l d t f) := by
  rcases Kernel.Proofs.Registry.PC.PhysicalJournal.Checked.SlotModel.ProcessRun.ForkAtTarget.choose
      target roles live can res valid with ex | ⟨c,diff,big,free,prep⟩
  · exact absurd ex miss
  have first := journalLeaf (k := l) (sig := sig) sel he prep mt
    fun _ post => source_tables (away_source p post.2)
  have dmaOf : ∀ {t f}, Span e sig (PrepP w e sig p) l d t f →
      FlowCert.DmaBacked f.cpu.external := fun path =>
    path.fold (fun _ t => FlowCert.DmaBacked t.cpu.external) dma fun _ _ _ _ back edge step =>
      RunService.replay_aperture edge
        (step.elim (fun g => g.altered.kernel.replays) (fun g => g.1.1.replays he)) back
  obtain ⟨m,total⟩ := RunGuardCold.Cost.bindVariable
    (first.map (Q := PrepL w e sig p) fun _ _ _ _ _ g => .inl g)
    (S := PrepDoneP w e sig rs (s j).cpu.external p l d) (by
      rintro t a ⟨span,_,sa,ka,da,mx,z,⟨pend,fc⟩,mz⟩
      have path : Span e sig (PrepP w e sig p) l d t a := span.map fun _ _ _ _ _ g => .inl g.fstep
      have now := pend.transfer mz
      have toA : Frame (fun q => Inputs q ∧ ¬ PrepScratch p q) d.cpu.external a.cpu.external :=
        fun q hq => ((mz.mem q hq.1).trans (fc q fun hw => hq.2 (.inl hw))).trans
          (mt.mem q hq.1).symm
      rcases now.branch with ⟨pc,sp,vs⟩ | ⟨pc,src,sp,word⟩
      · exact ⟨0,.here ⟨path,c,diff,big,free,sa,ka,da,mx,dmaOf path,
          now.resources.source sa pc sp now.regs now.saved now.pre vs,now.resources,toA⟩⟩
      have save := Direct.Schedule.Family.forkSaveRx (k := t) (sig := sig) he sa
        (Direct.Matches.refl (view a)) pc src sp word
      refine ⟨2,(save.map (Q := PrepL w e sig p) fun _ _ _ _ _ g => .inr g).history.weaken ?_⟩
      rintro u f ⟨more,_,sf,kf,df,mxf,saved,stack⟩
      have okA : FxState.ValidMXCSR a.cpu.MXCSR := by rw [mx]; exact ok
      obtain ⟨copy,fres⟩ := now.after_save sf okA saved stack
      have whole := path.trans (more.map fun _ _ _ _ _ g => g.forget)
      have toF : Frame (fun q => Inputs q ∧ ¬ PrepScratch p q) d.cpu.external f.cpu.external :=
        fun q hq => (saved.frame q ⟨hq.1,fun hr => hq.2 (.inr hr)⟩).trans (toA q hq)
      exact ⟨whole,c,diff,big,free,sf,ka.trans kf,da.trans df,mxf.trans mx,dmaOf whole,copy,fres,
        toF⟩)
  exact ⟨_,by omega,total.history.weaken fun ⟨_,lo,done⟩ => ⟨lo,done⟩⟩
end PrepL

end Kernel.Proofs.Direct.SlotModel.ProcessRun.Family
