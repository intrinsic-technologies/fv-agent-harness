import Kernel.Proofs.ProcessFileBytesSelect

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open SlotModel.DwordCompare.Write (Source RawPost)
open ProcessFiles.WriteLeaf (Result Splice Owned)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
    {k : Nat} {a : PlatformState} {s ret : Addr} {i : Fin 16} {d : Fin 32} {o : Fin 128}

theorem markedWrite (hw : valid w) (Ci : C → i ≠ 0)
    (handler : SlotModel.Trap.Handler w e sig)
    (src : Source w i s ret (view a)) (own : Owned a.cpu.external)
    (ready : SlotModel.HighCert.Ready w e a) (seg : SlotModel.Trap.Segments a)
    (kc : SysTransition.kernelCode a.cpu.CS)
    (fd : (view a).regs[6] = bump d.val) (slot : slotNumber a.cpu.external i d = o.val+1)
    (kind : ofKind a.cpu.external o.val = 1 ∨ ofKind a.cpu.external o.val = 2) :
    ∃ n v, 0 < n ∧ ProcessFiles.Ordinary.Cost e sig (Marked w C (view a) o v e sig) n k a
      (fun _ c => SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (fun z => Result w (view a) i s ret o Splice z ∧ z.regs[0] = v) c ∧
        SysTransition.kernelCode c.cpu.CS ∧ ∀ r : Unwritten (view a) o v, r.holds c.cpu.external) := by
  rcases Staging.select hw Ci src fd slot kind with ⟨n,v,quick⟩ | ⟨reg,n,start⟩
  · have pos := SlotModel.DwordCompare.Write.ATrackTP.pos quick.toP
      (fun h => RawPost.not_entry src h.1.raw)
    exact ⟨n,v,pos,Staging.beginMarked hw src quick handler ready seg kc⟩
  obtain ⟨m,v,pos,small,body⟩ := observedBody hw C handler src reg own
  refine ⟨n+(m+(SlotModel.DwordCompare.Write.checkCost v+4)),v,by omega,
    CopyGuard.Caller.PlanCost.bind
      (Staging.beginMarked (o := o) (v := v) (k := k) hw src start handler ready seg kc) ?_⟩
  rintro j b ⟨⟨rd,sg,kb,db,cb,pb,y,entry,matchB,frB⟩,codeB,_⟩
  refine CopyGuard.Caller.PlanCost.bind (body (k := j) entry rd sg matchB frB codeB) ?_
  rintro l c ⟨⟨rd',sg',kc',dc,cc,pc,z,record,matchC,frC⟩,codeC,live⟩
  have finish := Staging.finish (C := C) src reg small entry record
  refine CopyGuard.Caller.PlanCost.weaken
    (Staging.mark (k := l) hw finish handler rd' sg' matchC frC codeC live) ?_
  rintro _ _ ⟨⟨rd'',sg'',kd,dd,cd,pd,out⟩,codeD,last⟩
  exact ⟨⟨rd'',sg'',(kb.trans kc').trans kd,(db.trans dc).trans dd,(cb.trans cc).trans cd,
      fun p hp => pd p (pc p (pb p hp)),out⟩,codeD,last⟩

end Kernel.Proofs.Direct.ProcessFileBytes
