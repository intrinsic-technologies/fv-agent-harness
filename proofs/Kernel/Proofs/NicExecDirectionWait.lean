import Kernel.Proofs.NicExecDirectionStop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b : PlatformState} {i : Nat}

theorem AtReset.waitBootPC (h : AtReset w e b a) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (PC.protect (StopStep w e sig)) 6 i a
      (fun j c => StringStep a c ∧ AtWait w e b c ∧
        ∃ l t, ResetWrite w e sig 0x209454 i a l t ∧ Span e sig NicAdmin.Silent l t j c ∧
          Span e sig (RunIngress.BootCheck e sig) l t j c) := by
  have bar := stopProgramPC (i := i) (sig := sig) he h.ready h.idle h.pc h.base
  refine (bar.map (Q := PC.protect (StopStep w e sig)) fun _ _ _ _ _ u => ⟨.inr u.1,u.2⟩).bind (m := 3) ?_
  rintro k d ⟨barDF,ready,ip,regs,reset,addr,mem,l,t,cmd,config⟩
  have stack : d.cpu.GPR[4] = 0x123fe70 := by rw [regs,h.sp]
  have call := (StringStep.guarded (i := k) (sig := sig) he ready.toReady
    (LoaderBoundary.Direction.Checked.NicExec.stopWait (x := view d) ip stack).direction).history
  refine (call.map (Q := PC.protect (StopStep w e sig)) fun _ _ _ _ _ u => ⟨.inl (.guard u.1),u.2⟩).weaken ?_
  rintro j c ⟨path,_,callDF,live,x,atCall,mt,stable⟩
  have quiet : Span e sig (Quiet w e sig) k d j c := path.map fun _ _ _ _ _ q => q.1.1
  obtain ⟨dev,cfg,ptr,silent⟩ := NicAdmin.ResetPhase.quiet_span (r := .resetting)
    reset ready.dma quiet
  have post : Frame (WaitOutside w) d.cpu.external c.cpu.external :=
    (atCall.frame.mono fun _ hp => hp.2).trans (stable.mono fun _ hp => hp.1.1)
  have kept : Frame (WaitOutside w) a.cpu.external c.cpu.external :=
    (mem.mono fun _ hp => hp.1).trans post
  have hw := live.cpu.world
  have final := readyAfter ready quiet live (stopTables hw (post.mono fun _ hp => WaitOutside.narrow hp))
  have gprs : c.cpu.GPR = x.regs := mt.regs
  have bx : x.regs[3] = d.cpu.GPR[3] := atCall.bx
  have words := waitWords hw kept
  have area : Inside (Window 0x62a9d8 8) 0x62a9d8 8 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  obtain ⟨r,saved⟩ := h.saved
  refine ⟨barDF.trans callDF,⟨final,mt.pc.trans atCall.pc,by rw [gprs]; exact atCall.sp,?_,
    by rw [gprs]; exact atCall.di,by rw [gprs]; exact atCall.si,
    by rw [gprs,bx,regs,h.base],dev,?_,⟨r,saved.waitFrame hw kept⟩,
    (words.load (a := 0x62a9d8) (n := 32) (area.sub 0 4 (by decide))).trans h.off,
    (words.load (a := 0x62a9dc) (n := 32) (area.sub 4 4 (by decide))).trans h.code,
    h.frame.trans (kept.mono fun _ hp => WaitOutside.narrow hp)⟩,?_⟩
  · exact (mt.mem.load (a := 0x123fe68) (n := 64) (by direct_guard [])).trans atCall.read
  · rw [cfg,NicAdmin.response_ptr_frame _ (ptr.mono fun _ hp => .inr hp)]
    exact addr
  · exact ⟨l,t,cmd,config.silent.trans silent,config.boot.trans
      (RunIngress.BootCheck.phase (r := .resetting) reset quiet (fun q => q.tracked.quiet.2.2))⟩

theorem toWaitBootPC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (down : memLoad b.cpu.external 0x62a9d8 32 = 0) :
    Resume.PlanCost e sig (PC.protect (StopStep w e sig)) (failureCount (view b) + 14) i b
      (fun j c => StringStep b c ∧ AtWait w e b c ∧ BootThroughReset w e sig i b j c) := by
  have pre := (toResetPC (i := i) (sig := sig) he h idle pc sp down).history
  refine (pre.map (Q := PC.protect (StopStep w e sig)) fun _ _ _ _ _ u => ⟨.inl u.1,u.2⟩).bind (m := 6) ?_
  rintro k a ⟨path,_,firstDF,atReset⟩
  refine (atReset.waitBootPC (i := k) (sig := sig) he).weaken ?_
  rintro j c ⟨lastDF,post,l,t,write,silent,boot⟩
  exact ⟨firstDF.trans lastDF,post,k,a,l,t,path.map (fun _ _ _ _ _ q => q.1),write,silent,boot⟩

theorem toWaitPC (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (down : memLoad b.cpu.external 0x62a9d8 32 = 0) :
    Resume.PlanCost e sig (PC.protect (StopStep w e sig)) (failureCount (view b) + 14) i b
      (fun j c => StringStep b c ∧ AtWait w e b c ∧ ThroughReset w e sig i b j c) := by
  apply (toWaitBootPC (sig := sig) (i := i) he h idle pc sp down).weaken
  rintro _ _ ⟨step,post,path⟩
  exact ⟨step,post,path.toThroughReset⟩

end Kernel.Proofs.Direct.NicExec
