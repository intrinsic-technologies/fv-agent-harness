import Kernel.Proofs.PipeRetrySuspendBody
import Kernel.Proofs.PipeRetrySuspendTail
import Kernel.Proofs.ProcessPipeCallFrame
import Kernel.Proofs.VisitFstatQueueFront

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold.Fresh
open SlotModel.SysTransition (IssuedCall CodeCheck ReadRowCheck suspendedReadPlan)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits VisitInvariant)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i j n : Nat} {x ip : Addr}

theorem scalarServiceFront (entry : PhysicalEntry LiveQueueVisits w e sig b i 0)
    (call : IssuedCall w e sig b i 0 n ip)
    (num : ProcessView.nr (traceWith e sig b) i ∈ [0,1])
    (ij : i < j) (cov : CoveredPrefix e sig b (j+1))
    (reg : (c6iMetalLayout.slotRange 0).contains x)
    (out : ¬ ProcessView.output (traceWith e sig b i) 0 x)
    (diff : PhysicalMemory.read (traceWith e sig b (j+1)).cpu.external x ≠
      PhysicalMemory.read (traceWith e sig b j).cpu.external x) :
    ∃ m a, i < m ∧ m ≤ j ∧ Approach w e sig b m a ∧
      (SlotModel.Schedule.stateWord a.cpu.external 0 = 1 ∨
        (SavedIssue w e sig b i 0 ip (regRax (traceWith e sig b i).cpu) 2 a ∧
          Frame (UserState.Reads 0) (traceWith e sig b i).cpu.external a.cpu.external)) := by
  have physical : PhysicalEntry VisitInvariant w e sig b i 0 :=
    (LiveReplay.Checked.Kernel.Proofs.Direct.NetRun.DenialVisit.PhysicalEntry.serviceEntry
      entry).backedVisit.forgetBacking
  have hw := entry.here.boot.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at num
  obtain ⟨c0,front⟩ := SlotModel.FsRun.FamilyFiles.FstatVisit.entryPlanKeep physical call
    (cost := 183) (by
      intro v origin
      rcases num with rd | wr
      · exact VisitRead.routedRead origin (BitVec.eq_of_toNat_eq rd)
      exact VisitWrite.routedWrite origin (BitVec.eq_of_toNat_eq wr))
  obtain ⟨l,h,lo,lj,_,atH,_,hm,k,a,pre,ent,hist,_,rd,kc,kp,dk,v,y,fresh,hd,mt⟩ :=
    Suspended.beforeChange front rfl ij cov diff (fun hit => Suspended.ordinary hw reg hit.2)
  have route : ProcessPipeCall.DispatchRoute w e sig b i 0 ip l h :=
    ⟨k,a,pre,ent,hist,rd,kc,kp,dk,v,y,fresh,hd,mt⟩
  have fr := route.reads entry call 0
  have root := kp.root.trans ent.selected.root
  rcases num with read | write
  · have nr : regRax (traceWith e sig b i).cpu = 0 := BitVec.eq_of_toNat_eq read
    have args := ProcessPipeCall.freshArguments ent.origin fresh hd mt
    have hd0 : SlotModel.SysTransition.Handler y 0 0x200cae v := by rw [nr] at hd; exact hd
    obtain ⟨ready,seg,callR,stk,ctx,fs,arg,code,_⟩ :=
      readEntry call entry.src pre ent hist rd kc fresh hd0 mt
    obtain ⟨len,le,m,_,path⟩ := suspendedReadPlan (sig := sig) (j := l)
      call.env ready seg callR stk ctx fs arg (by decide) code rfl
    have pair := Suspended.pairedRead b hw hm (by
      intro p act
      rw [root,Direct.Schedule.active_slot] at act
      exact (Option.some.inj act).symm) path
    have off := Suspended.buffer ctx.tree rfl args fr read le out
    obtain ⟨r,c,long,rj,span,actual,res,cs⟩ := Suspended.beforeChange pair atH lj cov diff
      (fun hit => Suspended.store hw reg off (CodeCheck.control hit.1).1)
    have rp := finishOf entry.src call pre ent hist rd kc kp dk fresh hd0 mt
      (span.map fun _ _ _ _ _ hit => .inr (.inr hit.2))
      (span.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
      (RunGuardCold.mxcsrSpan span fun hit => (CodeCheck.check hit.1).1.1.1.2)
      res (fun _ result => Suspended.readDone result) cs
    exact Suspended.tail entry call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
      (by omega) rj actual rp (fun block => fr.trans (ProcessPipeCall.readBlocked hw stk res block 0))
      cov reg diff
  have nr : regRax (traceWith e sig b i).cpu = 1 := BitVec.eq_of_toNat_eq write
  have hd1 : SlotModel.SysTransition.Handler y 1 0x200cae v := by rw [nr] at hd; exact hd
  obtain ⟨ready,seg,src,code⟩ := writeEntry call entry.src pre ent hist rd kc fresh hd1 mt
  obtain ⟨m,_,path⟩ := SlotModel.SysTransition.writeTrapPlanSK (C := (0 : Fin 16) ≠ 0)
    (sig := sig) (k := l) call.env hw id src ready seg code
  have pair := VisitRead.pairedBody b path hm root hw
    (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_dma hp)
    (fun _ _ hp => SlotModel.SysTransition.PoolLog.not_nic hw hp)
  obtain ⟨r,c,long,rj,span,actual,res,cs⟩ := Suspended.beforeChange pair atH lj cov diff
    (fun hit => Suspended.store hw reg (Suspended.pool w reg) (CodeCheck.control hit.1).1)
  have rp := finishOf entry.src call pre ent hist rd kc kp dk fresh hd1 mt
    (span.map fun _ _ _ _ _ hit => .inr (.inr hit.2))
    (span.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1)
    (RunGuardCold.mxcsrSpan span fun hit => (CodeCheck.check (ReadRowCheck.body hit.1)).1.1.1.2)
    res (fun _ result => writeDone rfl src result) cs
  exact Suspended.tail entry call (by rw [nr]; unfold Assembly.Slice.RetryNumber; decide)
    (by omega) rj actual rp (fun _ => fr.trans (ProcessPipeCall.writeFrame hw src res 0)) cov reg diff

end Kernel.Proofs.Direct.ProcessSwitch
