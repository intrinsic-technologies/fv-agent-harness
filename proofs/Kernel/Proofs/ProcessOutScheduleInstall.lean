import Kernel.Proofs.ProcessOutScheduleInstallProgress
import Kernel.Proofs.ProcessOutScheduleChoice

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open SlotModel.Schedule (ChangeBytes InstallBytes stateWord)
open SlotModel.FaultDispatch (RestorePoint)
open ProcessSwitch (trapPreserved)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {R : Relation} {T : Target}

theorem installWithFrames (rules : RowRelation R) (law : PositionLaw R) : InstallWithFrames R := by
  intro w e sig b u ret k x i t p run pick le
  rcases p.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · obtain ⟨owner,n,pos,plan⟩ :=
      Kernel.Proofs.ProcessOutScheduleKernel.Kernel.Proofs.Direct.ProcessSwitch.install
        p kernel (allowed.imp_right And.right) pick run
    rcases Install.progress rules plan p.actual p.covered p.ready.core.priv le
        (fun step => step.1.1.1.check.priv.2)
        (fun step => law (Install.Tick.position p.boot.1 p.boot.2.1 step)) with
      done | ⟨l,y,lo,lt,head,_,_,out⟩
    · exact .inl done
    exact .inr ⟨l,y,by omega,lt,head,
      fun _ => out.frame.mono fun _ hp => ChangeBytes.held owner hp,.inl out.landing⟩
  obtain ⟨n,cost,load⟩ := (p.scan p.clearOwner).loadTrace allowed ctx pick run
  have log := load.map (Q := ParkScanTick w e sig (some 0)) fun _ _ _ _ _ hit => .inl hit
  rcases Install.progress rules log p.actual p.covered ctx.ready.core.priv le
      (fun step => step.root.1.1.1.priv.2) (fun step => rules.scan p.boot.1 step) with
    done | ⟨q,z,lo,qt,head,_,_,pre,ctx',loc,outer,active,status,_⟩
  · exact .inl done
  have h := pre.state
  have hb := h.boot
  have gdt := h.common.tables.gdt (UserInstr.placeholder_boot hb)
  have plan := SlotModel.Schedule.carry_prior
    (Kernel.Proofs.ProcessOutScheduleTrap.Kernel.Proofs.Direct.SlotModel.FaultDispatch.restoreReachedPhys
      (k := q) (sig := sig) hb.2.1 hb.1 ctx' loc (h.loadTarget active) h.common.memory gdt) h.prior
  rcases Install.progress rules plan h.actual h.covered ctx'.ready.core.priv (Nat.le_of_lt qt)
      (fun step => Install.TrapStep.priv step)
      (fun step => law (Install.TrapStep.position hb.1 step)) with
    done | ⟨d,c,bound,dt,rest,path,act,r,pr⟩
  · exact .inl ⟨rules.trans (by omega) (Nat.le_of_lt qt) head done.1,done.2⟩
  have word : memLoad c.cpu.external 0x123ff48 64 = ret :=
    (r.loaded.frame.load (n := 64) InstallBytes.outer).trans outer
  have typed := path.map fun _ _ _ _ _ hit => Install.TrapStep.restore hit
  have point : RestorePoint w e sig b q z i ret d c :=
    ⟨typed.map fun _ _ _ _ edge hit => hit.checked edge,typed,bound,r,word,pr,
      (path.traced h.actual h.covered).1,act⟩
  have fr := pre.frame.mono (Q := ParkOutside) fun _ hp => ParkOutside.idle hp
  have keep := trapPreserved hb.1 point
  refine .inr ⟨d,c,by omega,dt,rules.trans (by omega) (by omega) head rest,?_,
    .inr ⟨q,z,point,h,allowed,active,(keep.peer i).state.trans active,status.frame (keep.peer i)⟩⟩
  intro v
  exact (ParkOutside.peer fr v).held.trans (keep.peer v).held

theorem choicePositionLaw : ChoicePositionLaw R T :=
  fun rules law => choicePositions (installCutOf (installWithFrames rules law)) rules law

theorem choicePoolLaw : ChoicePoolLaw R T :=
  fun rules law => choicePositionLaw rules (poolPosition law)

theorem choiceLaw : ChoiceLaw R T := choiceTables choicePoolLaw

theorem choiceCut (reject : RejectCuts) : ChoiceCut := choiceBetween choiceLaw reject

end Kernel.Proofs.Direct.ProcessOutside.ScheduleProof
