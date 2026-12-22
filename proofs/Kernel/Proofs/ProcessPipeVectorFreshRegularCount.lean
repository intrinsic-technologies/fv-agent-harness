import Kernel.Proofs.ProcessPipeVectorFreshRegularAnswer
import Kernel.Proofs.ProcessPipeVectorFreshPlans
import Kernel.Proofs.ProcessOutVectorCount

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVector.Regular
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open Kernel.Proofs.KernelObjects.FdPipe (slotNumber)
open Kernel.Proofs.KernelObjects.Ramfs (ofKind)
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open SlotModel.SysTransition
open RunGuardCold.Fresh (Tick EndAt writevFreshEntry writevEndAt finishAt kept_files)
open ProcessPipeCall (DispatchRoute fields freshArguments)
open ProcessOutside (VectorCountPlan)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a : PlatformState} {j u m : Nat} {i : Slot} {ip : Addr}

theorem descriptor (route : DispatchRoute w e sig b j i ip u a)
    (file : File (traceWith e sig b j) i) :
    ∃ (d : Fin 32) (o : Fin 128), (view a).regs[6] = bump d.val ∧
      slotNumber a.cpu.external i d = o.val + 1 ∧ ofKind a.cpu.external o.val = 1 := by
  obtain ⟨d,o,fd,slot,kind⟩ := file
  obtain ⟨_,x,_,ent,hist,_,_,_,_,_,_,fresh,hd,mt⟩ := route
  have fr := hist.fold (fun _ y => Frame Registry.fileBytes x.cpu.external y.cpu.external)
    (.refl _) fun _ _ _ _ prev _ hit => prev.trans (hit.1.frame.mono kept_files)
  have files : Frame Registry.fileBytes (traceWith e sig b j).cpu.external a.cpu.external :=
    (ent.frame.mono fun _ hp => FsRun.Records.input (FsRun.records_of_files hp)).trans fr
  have same := FsRun.SameChannels.of_files files
  refine ⟨d,o,(freshArguments ent.origin fresh hd mt).fd.trans fd,?_,?_⟩
  · rw [FsRun.slot_read,FsRun.fd_low,← same.fd,← FsRun.fd_low,← FsRun.slot_read]
    exact slot
  apply BitVec.eq_of_toNat_eq
  rw [(fields a.cpu.external o).1,← same.kind o,
    ← (fields (traceWith e sig b j).cpu.external o).1,kind]

theorem countEnd (b : PlatformState) (hw : valid w) (hm : restricted w a.cpu.external)
    (root : a.cpu.CR3 = c6iMetalLayout.slotPml4 i) (kc : SlotModel.KernelState a)
    (plan : Resume.PlanCost e sig (CodeCheck (fun _ => False) (SlotModel.HighCopy.PoolLog w)
      w e sig (TameKcR (i ≠ 0) (NonRow ParkKeep) e sig)) m u a (fun _ c =>
      (SlotModel.HighCert.TrapResult (fun _ => False) w e a
        (SlotModel.VectorIO.Writev.WritevDone w 0x123fda0 0x200cae (view a)) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) ∧ (view c).regs[0] ≠ kBlock)) :
    Resume.PlanCost e sig (SameState i) m u a (fun r c =>
      EndAt w e sig b u a r c ∧ (view c).regs[0] ≠ kBlock ∧ ReadsKept i true a c) := by
  have carry := costCarry (X := fun t x _ _ => ReadsAt e sig t x)
    (H := fun _ x => x.cpu.CR3 = c6iMetalLayout.slotPml4 i) plan root (by
      intro t x y o _ hit cr
      refine ⟨?_,(CodeCheck.control hit).1.kept.root.trans cr⟩
      by_cases zero : i = 0
      · apply reads_service
        intro slot active
        rw [(SlotModel.Kept.raise x (sig t)).root,cr,Direct.Schedule.active_slot] at active
        exact (Option.some.inj active).symm.trans zero
      exact (CodeCheck.check hit).2 zero)
  have paired := PipeEffects.pairedRows (J := SlotModel.HighCopy.PoolLog w) b carry
    (fun hit => ⟨⟨CodeCheck.control hit.1,(CodeCheck.check hit.1).1,fun _ => hit.2⟩,
      CodeCheck.skip hit.1⟩) hm hw (fun _ _ hp => PoolLog.not_dma hp)
        (fun _ _ hp => PoolLog.not_nic hw hp)
  refine (paired.history.map (Q := SameState i) ?_).weaken ?_
  · intro _ _ _ _ _ hit
    have fr := ProcessPipeCall.keepNonRow hw (CodeCheck.control hit.1.1).1
      (CodeCheck.check hit.1.1).1.1
    exact (fr.mono (Q := ProcessRun.RoleBytes) fun _ hp => NonRow.role hp).load
      (n := 32) (ProcessRun.role_inside i (off := 688) (by decide) (by decide))
  rintro r c ⟨body,_,out⟩
  obtain ⟨⟨res,code⟩,free⟩ := out.1.2.2.1
  have ticks := body.map (Q := Tick w e sig b) fun _ _ _ _ _ hit => .inr (.inr hit.2)
  have secure := body.map (Q := SlotModel.HighCert.TrapSecure (fun _ => False)
    (SlotModel.HighCopy.PoolLog w) w e sig) fun _ _ _ _ _ hit => (CodeCheck.control hit.1.1).1
  have mx := RunGuardCold.mxcsrSpan body (fun hit => (CodeCheck.check hit.1.1).1.2)
  have done := writevEndAt kc ticks secure mx res code
  exact ⟨done,free,keepReads hw secure done (fun v _ => writeAway v)⟩

theorem countBodies (counts : VectorCountPlan) : CountBodies := by
  intro w e sig b j i n ip u a entry call start num file
  have route : DispatchRoute w e sig b j i ip u a := start.2
  obtain ⟨d,o,fd,slot,kind⟩ := descriptor route file
  obtain ⟨hm,_,_,pre,ent,hist,rd,kc,kp,dk,_,_,fresh,hd,mt⟩ := start
  have raw : (regRax (traceWith e sig b j).cpu).toNat = 3 := num
  rw [raw] at hd
  obtain ⟨ready,seg,caller,env,fs,_,io,code⟩ :=
    writevFreshEntry call entry.src pre ent hist rd kc fresh hd mt
  obtain ⟨cost,pos,plan⟩ := counts (sig := sig) (j := u) (C := i ≠ 0)
    (d := d) (o := o) call.env caller env (by decide) id fd slot (.inl kind) ready seg fs io code
  have run := countEnd b rd.world hm (kp.root.trans ent.selected.root) kc plan
  refine ⟨cost,pos,run.weaken ?_⟩
  rintro r c ⟨done,free,frames⟩
  exact ⟨finishAt entry.src call pre ent hist rd kp dk fresh hd mt done,free,
    fun v req => (route.reads entry call v).trans (frames v req)⟩

theorem regularVector (plans : VectorPlans) (counts : VectorCountPlan) : RegularVector :=
  ofBodies (@VectorPlans.loggedBodies _ plans) (@countBodies _ counts)

end Kernel.Proofs.Direct.ProcessPipeVector.Regular
