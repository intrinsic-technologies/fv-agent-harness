import Kernel.Proofs.RestartKernel
import Kernel.Proofs.UserFaultLeafReturnVisit

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeVisit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open RunGuardCold
open ProcessSwitch hiding Frames Restart
open SlotModel.Schedule (stateWord LoadSite InstallBytes)
open SlotModel.FaultDispatch (RestorePoint Context restoreReachedPhys)
open SlotModel.SysTransition (CanResume)
open Assembly.Slice (PeerReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
set_option pp.structureInstances false

namespace Restart
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z g : PlatformState} {k t m : Nat} {i : Fin 16} {ret : Addr} {o : StepObs}

theorem Still.faultInstall (hw : valid w)
    (step : FaultInstallStep w e sig i k x y o) : Still x y := by
  rcases step with h | sw
  · exact Still.files (h.1.1.2.1.mono fun _ hp => .inr hp)
  exact Still.stable hw sw.stable

theorem Still.trapReap (release : ReleaseCounts) (hw : valid w)
    (step : TrapReapOccupied w e sig g i k x y o) : Still x y := by
  cases step.1 with
  | release h => exact release h
  | unmap h => exact Still.files ((h.frame hw).mono fun _ hp => .inl (.inr hp))
  | orphan h => exact Still.files (h.detail.control.1.1.1.2.2.mono fun _ hp => .inl hp)
  | pop h => exact Still.files (h.control.1.1.1.2.2.mono fun _ hp => .inl (.inr hp))
  | scan h => exact Still.files ((h.frame hw).mono fun _ hp => .inl (.inr hp))

private theorem noTrapSaved (stop : Cut e sig b k t) (reply : PeerReply x.cpu.external i)
    (p : RestorePoint w e sig b m z i ret k x)
    (h : WaitingScan w e sig b m z none ret) (allowed : ret = 0x20749b ∨ ret = 0x2071d0)
    (ok : CanResume i x.cpu.external) : False := by
  have loaded := p.reached.loaded
  rcases loaded.ctx.ss with kss | ⟨_,null⟩
  · have sel : SlotModel.Trap.Selected w e i x :=
      ⟨loaded.ctx.ready,loaded.ctx.segments,loaded.ctx.system,loaded.ctx.image,loaded.root,
        p.reached.memory,loaded.ctx.busOff⟩
    have ks : SlotModel.KernelState x := ⟨.inl loaded.ctx.cs,kss,loaded.ctx.data⟩
    have plan := ReturnLog.savedAtFiltered (k := k) (sig := sig)
      (sel.toSlot ks) h.boot.2.1 (loaded.reloadReturn allowed p.word reply.mode ok)
      loaded.ordinary p.reached.mxcsr p.prior p.reached.gdt
    obtain ⟨d,c,lo,hi,_,act,_,cpu⟩ := stop.byChange plan
      (fun step => Still.filtered (step.keeps h.boot.1)) p.actual p.covered
    exact stop.noUser (by omega) hi act cpu.ready.slot.user.cpl
  have plan := loaded.savedNullReturn (l := k) (sig := sig) h.boot.2.1 allowed p.word reply.mode ok
    p.reached.memory p.reached.mxcsr p.prior p.reached.gdt null
  obtain ⟨d,c,lo,hi,_,act,_,cpu⟩ := stop.byChange plan
    (fun step => Still.filtered (savedReturnKeeps.keeps h.boot.1 step)) p.actual p.covered
  exact stop.noUser (by omega) hi act cpu.ready.slot.user.cpl

theorem trapLanding (release : ReleaseCounts) (reads : RejectionReads) (stop : Cut e sig b k t)
    (p : RestorePoint w e sig b m z i ret k x) (h : WaitingScan w e sig b m z none ret)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (run : stateWord z.cpu.external i = 1) :
    Rescan w e sig b k x t := by
  have loaded := p.reached.loaded
  have peer := (trapPreserved h.boot.1 p).peer i
  have status := (h.runnablePeer run).2.frame peer
  cases status with
  | blocked wait _ _ => exact absurd (wait.symm.trans (peer.state.trans run)) (by decide)
  | fresh _ ctx lo hi =>
    have plan := freshTrapReturnReturn (l := k) (sig := sig) h.boot.2.1 loaded
      p.reached.memory p.reached.mxcsr p.reached.gdt p.word allowed ctx lo hi
    obtain ⟨d,c,lower,upper,_,act,out⟩ := stop.byChange plan
      (fun step => Still.filtered (freshReturnKeeps.keeps h.boot.1 step)) p.actual p.covered
    exact (stop.noUser (by omega) upper act out.atUser.ready.slot.user.cpl).elim
  | saved _ reply =>
    have bad : ¬ CanResume i x.cpu.external := noTrapSaved stop reply p h allowed
    have plan := loaded.richBadReturnPhys (l := k) (sig := sig) h.boot.2.1 allowed p.word
      reply.mode bad
    obtain ⟨r,a,lower,upper,steps,act,path,bound,gctx,root,keep,data,out⟩ := stop.byChange plan
      (fun step => Still.files (step.1.1.2.1.mono fun _ hp => .inr hp)) p.actual p.covered
    have tf := RunGuardCold.RestorePoint.failure p h run (path.map fun _ _ _ _ _ s => s.1)
      bound gctx root keep data out
    obtain ⟨n,_,reap⟩ := tf.roundOccupied
    obtain ⟨d,c,_,hi,_,_,j,u,done,_,scan,_⟩ := (stop.tail (by omega) upper).byChange reap
      (fun step => Still.trapReap release h.boot.1 step) act (steps.traced p.actual p.covered).1
    obtain ⟨_,_,_,_,sweep,_,lo,_,_,endTime,_⟩ := done.history
    obtain ⟨_,_,_,rel,_,_,_,_,clean⟩ := sweep.history
    exact ⟨j,u,by omega,by omega,tf.scan done,done.entry,trapFrames reads tf done⟩

private theorem installAt (stop : Cut e sig b k t) (h : WaitingScan w e sig b k x none ret)
    (ctx : Context w e x) (loc : LoadSite i x) (outer : memLoad x.cpu.external 0x123ff48 64 = ret)
    (active : stateWord x.cpu.external i = 1) :
    ∃ d c, k + 27 ≤ d ∧ d ≤ t ∧ RestorePoint w e sig b k x i ret d c := by
  have hb := h.boot
  have gdt := h.common.tables.gdt (UserInstr.placeholder_boot hb)
  have plan := SlotModel.Schedule.carry_prior
    (restoreReachedPhys (k := k) (sig := sig) hb.2.1 hb.1 ctx loc
      (h.loadTarget active) h.common.memory gdt) h.prior
  obtain ⟨d,c,lo,hi,path,act,r,pr⟩ := stop.byChange plan
    (fun tick => Still.faultInstall hb.1 tick) h.actual h.covered
  have word : memLoad c.cpu.external 0x123ff48 64 = ret :=
    (r.loaded.frame.load (n := 64) InstallBytes.outer).trans outer
  have typed := path.map fun _ _ _ _ _ s => FaultInstallStep.restore s
  exact ⟨d,c,lo,hi,typed.map fun _ _ _ _ edge hit => hit.checked edge,typed,lo,r,word,pr,
    (path.traced h.actual h.covered).1,act⟩

theorem trapSelection (release : ReleaseCounts) (reads : RejectionReads) (stop : Cut e sig b k t)
    (p : ParkFacts w e sig b none ret false k x)
    (allowed : ret = 0x20749b ∨ ret = 0x2071d0) (ctx : Context w e x)
    (pick : ParkChoice i ret (view x)) (run : stateWord x.cpu.external i = 1) :
    Rescan w e sig b k x t := by
  obtain ⟨n,_,plan⟩ := (p.scan p.clearOwner).loadTrace allowed ctx pick run
  obtain ⟨q,z,lo,hi,path,_,pre,ctx',loc,word,active,_⟩ := stop.byChange plan
    (fun step => Still.files (step.control.1.1.1.2.2.mono fun _ hp => .inl (.inr hp)))
    p.actual p.covered
  obtain ⟨d,c,bound,lt,point⟩ := installAt (stop.tail (by omega) hi) pre.state ctx' loc word active
  have lower : k ≤ d := by omega
  have scanPath := path.map (Q := ParkScanTick w e sig (some 0)) fun _ _ _ _ _ s => .inl s
  have fr := pre.frame.mono (Q := ParkOutside) fun _ hp => ParkOutside.idle hp
  have before : PreservedSlots x z :=
    ⟨ParkOutside.peer fr,(ProcessSwitch.Frames.scan p.boot.1 scanPath fr i).reads⟩
  exact (trapLanding release reads (stop.tail lower lt) point pre.state allowed active).earlier lower
    (AllFrames.preserved (before.trans (trapPreserved p.boot.1 point)))

theorem selection {u : Option (Fin 16)} (release : ReleaseCounts) (reads : RejectionReads)
    (stop : Cut e sig b k t) (facts : ParkFacts w e sig b u ret false k x)
    (pick : ParkChoice i ret (view x)) (run : stateWord x.cpu.external i = 1) :
    Rescan w e sig b k x t := by
  rcases facts.origin with ⟨allowed,kernel⟩ | ⟨rfl,allowed,ctx⟩
  · exact kernelSelection release reads stop facts kernel (allowed.imp_right And.right) pick run
  exact trapSelection release reads stop facts allowed ctx pick run
end Restart

end Kernel.Proofs.Direct.ProcessPipeVisit
