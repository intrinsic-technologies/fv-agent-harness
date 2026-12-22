import Kernel.Proofs.RunGuardFreshAnswer
import Kernel.Proofs.FamilyWait4BlockedTail
import Kernel.Proofs.RunGuardFreshRead
import Kernel.Proofs.ProcessDescriptorsPid

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.Fresh
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Assembly (Here Commons)
open Assembly.Slice (CheckedTick LaterUser PeerState)
open SlotModel.SysTransition (IssuedCall PidStep AtDispatchEntry AnswerWords GuardBytes slotNum)
open Kernel.Proofs.Direct.Schedule (procTF procTF_nat OutsideTF)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j n cost l : Nat} {i : Fin 16} {ip : Addr}

theorem Replied.blocked
    (p : Here w e sig b (j+1) (traceWith e sig b (j+1)))
    (src : LaterUser w e sig b j (traceWith e sig b j) i)
    (chk : UserRun.Checked w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (rp : Replied w e sig b j i ip l c) (pos : 0 < cost) (long : j+1+cost ≤ l)
    (eligible : Assembly.Slice.RetryNumber (regRax (traceWith e sig b j).cpu))
    (block : (view c).regs[0] = KernelObjects.Dispatch.kBlock) :
    Blocked.Ready w e sig b i j l c := by
  obtain ⟨k,a,pre,ent,body,desc,keep,kp,dk,same,mx,words⟩ := rp.route
  have hb := p.boot
  have hw := hb.1
  have o := ent.origin
  have keepJ : Frame (FreshKeep i) (traceWith e sig b j).cpu.external c.cpu.external :=
    (ent.frame.mono fun _ hp => hp.1).trans keep
  have guardsJ : Frame GuardBytes (traceWith e sig b j).cpu.external c.cpu.external :=
    FreshKeep.guards keepJ
  have retry : Assembly.Slice.ParkedRetry i (traceWith e sig b j) c.cpu.external := by
    obtain ⟨ax,_,dx,_,si,di,_,_,_⟩ := Direct.SysTransition.saved_arguments
      (traceWith e sig b j).cpu ip
    have saved := words
    rw [o.regs] at saved
    exact ⟨⟨(saved 14 (by decide)).read.trans ax,(saved 9 (by decide)).read.trans di,
      (saved 10 (by decide)).read.trans si,(saved 11 (by decide)).read.trans dx⟩,eligible⟩
  have answerWords : AnswerWords i (view a) (SlotModel.SysTransition.trapWord (view a).regs 14)
      c.cpu.external := by
    intro t ht
    by_cases h14 : t = 14
    · subst h14
      rw [ite_eq_left rfl]
      exact words 14 ht
    · rw [ite_eq_right h14]
      exact words t ht
  have stateAC (v : Fin 16) : SlotModel.Schedule.stateWord c.cpu.external v =
      SlotModel.Schedule.stateWord a.cpu.external v :=
    (FreshKeep.word keep v (off := 688) (k := 4) (by decide) (by decide)).load
      ⟨(ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).1,
        (ProcessRun.field_workspace v (off := 688) (n := 4) (by decide)).2.1,fun _ lo hi => ⟨lo,hi⟩⟩
  have stateJA : SlotModel.Schedule.stateWord a.cpu.external i =
      SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i :=
    ent.frame.load ((ProcessRun.field_workspace i (off := 688) (n := 4) (by decide)).mono
      fun _ hp => (Or.inl hp : Inputs _))
  have runJ : SlotModel.Schedule.stateWord (traceWith e sig b j).cpu.external i = 1 :=
    (ProcessRun.field_load (traceWith e sig b j) i (off := 688) (by decide)).trans
      (congrArg UInt32.toBitVec o.runnable)
  have liveA : Transport.live ProcessRun.lm a i := by
    have eq : (ProcessRun.field a i ProcessRun.lm.procStateOff).toBitVec = 1 :=
      (ProcessRun.field_load a i (off := 688) (by decide)).symm.trans (stateJA.trans runJ)
    change ProcessRun.field a i ProcessRun.lm.procStateOff = 1 ∨ _
    exact .inl (UInt32.toBitVec_inj.mp eq)
  have sel := ent.selected
  have seld : SlotModel.Selected w e i c :=
    ⟨rp.ready,rp.kernel,sel.system.transfer kp.regs,rp.ready.image sel.image (FreshKeep.tables keep),
      kp.root.trans sel.root,rp.memory,by rw [dk.debugctl]; exact sel.off⟩
  have path : Span e sig (Tick w e sig b) k a l c := body
  obtain ⟨owner,ch⟩ := src.user.system.channels
  obtain ⟨rolesK,chK⟩ := call.pidRegistry pre ch
  have fixK := ProcessDescriptors.Fixed.pidRegistry call pre src.user.system.fixed
  have roles := SlotModel.FaultDispatch.RolesCut.span_roles path ent.state ent.covered
    (fun hit _ => ⟨(hit.park hw).2.2.1,(hit.park hw).2.2.2.1⟩) rolesK
  have leK := SlotModel.FaultDispatch.RolesCut.span_le pre
  have channels := FsRun.Channels.of_span chK ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    ent.state ent.covered path (fun _ _ _ _ hit => (hit.park hw).2.2.2.2.2) same
    (fun v live => by
      by_cases eq : v = i
      · subst eq; exact liveA
      · exact RunGuardCold.parkLive (nr := 0) (.inl (stateAC v)) live) roles
  have fixL := fixK.of_span ⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩
    ent.state ent.covered path (fun _ _ _ _ hit => ⟨(hit.park hw).2.2.2.2.2,(hit.park hw).1.1.kernel⟩) same
  obtain ⟨dev,regs⟩ := src.user.system.device.covered hb chk call.covered src.registered
  have guarded := (pre.map (Q := RunService.GuardedCpu w e sig)
    fun _ _ _ _ _ s => s.guarded hw).trans
    (path.map fun _ _ _ _ _ s => (s.park hw).2.2.2.2.1)
  have svc := dev.guardedInterval hb call.covered guarded regs
  have tablesK := pre.fold (fun _ x => UserRun.TableFrame b x) (call.callerTables src.user)
    (fun _ _ _ _ prev _ s => prev.trans s.dispatch.descriptors)
  have driver : Frame RunService.DriverWord (traceWith e sig b (j+1)).cpu.external c.cpu.external :=
    fun q hq => ((FreshKeep.driver keepJ) q hq).trans (call.call.frame q hq.input).symm
  have common : Commons w e sig b l c :=
    ⟨roles,⟨owner,channels⟩,rp.tables.files,rp.tables.balanced,rp.tables.ends,tablesK.trans desc,
      rp.memory,svc.finish (driver.mono fun _ hp => .inl hp),fixL⟩
  have ticks : Span e sig (CheckedTick w e sig b) (j+1) (traceWith e sig b (j+1)) l c :=
    (pre.map (Q := CheckedTick w e sig b)
      fun _ _ _ _ _ hit => ⟨hit.tick b,KeyHandoff.GuardCheck.pid hit⟩).trans
      (path.map fun _ _ _ _ _ s => (s.park hw).1)
  refine ⟨⟨j+1,_,cost,p,pos,ticks,long⟩,⟨j,by omega,src.user.cpu.ready.slot.user.cpl⟩,rp.reply,
    rp.top,block,?_,?_,retry,⟨view a,_,answerWords⟩,seld,dk.ordinary ent.data,
    ⟨⟨rp.ready.present,rp.ready.precise⟩,⟨by rw [rp.kernel.ss]; rfl,by rw [rp.kernel.ss]; rfl,
      mx ent.conditions.mxcsr⟩,rp.prior,desc.gdt ent.conditions.gdt⟩,
    common,svc.registration,FreshKeep.peers keepJ src.peers,
    src.resources.keep rp.tables ⟨rp.io,rp.dma⟩ (keepJ.mono fun _ hp => resource_keep hp)⟩
  · rw [SlotModel.Schedule.current,SlotModel.SysTransition.current_load,
      SlotModel.SysTransition.same_current guardsJ,o.current]
    exact (by decide +kernel : ∀ v : Fin 16,
      v.val.toUInt32.toBitVec = (slotNum v).setWidth 32) i
  · exact (stateAC i).trans (stateJA.trans runJ)

end Kernel.Proofs.Direct.RunGuardCold.Fresh
