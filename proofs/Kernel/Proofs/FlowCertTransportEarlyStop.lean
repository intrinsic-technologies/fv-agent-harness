import Kernel.Proofs.FlowCertTransportEarlyClear

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicExec
open EntryRestore.Handoff (StringStep)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.toClear
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.stopReset
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.stopWait

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c : PlatformState} {i j k n : Nat} {r s : Regs} {on : Bool} {v : BitVec 32}

theorem toResetKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (down : memLoad b.cpu.external 0x62a9d8 32 = 0) :
    Resume.PlanCost e sig (Kept (ClearStep w e sig)) (failureCount (view b) + 8) i b
      (fun _ c => StringStep b c ∧ AtReset w e b c) := by
  have push := (guarded (sig := sig) (i := i) he h.toReady
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.toClear (x := view b) pc sp down).direction).history
  refine (push.map (Q := Kept (ClearStep w e sig)) fun _ _ _ _ _ q => q.relabel (.guard q.logged.1)).bind (m := 4) ?_
  rintro k a ⟨first,_,firstDF,live,z,⟨y,fail,stack⟩,matchA,fr⟩
  have store := (clearKept (sig := sig) (i := k) he live stack.pc matchA fr).history
  refine (store.map (Q := Kept (ClearStep w e sig))
    fun _ _ _ _ _ q => q.relabel (q.logged.1.1)).bind (m := 3) ?_
  rintro l d ⟨middle,_,hd,md,fd⟩
  have fields := clearFields (middle.map (Q := PC.protect (ClearKeep w e sig))
    fun _ _ _ _ _ chk => chk.logged)
  have storeDF : StringStep a d :=
    ⟨fields.1,congrArg dfBit fields.2⟩
  have regs : d.cpu.GPR = z.regs := md.regs
  have proof := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.stopReset (x := view d) md.pc
    (by change d.cpu.GPR[4] = _; rw [regs]; exact stack.sp)
    (by change d.cpu.GPR[7] = _; rw [regs]; exact stack.arg)
  have last := (guarded (sig := sig) (i := l) he hd proof.direction).history
  refine (last.map (Q := Kept (ClearStep w e sig)) fun _ _ _ _ _ q => q.relabel (.guard q.logged.1)).weaken ?_
  rintro j c ⟨final,_,lastDF,post,u,reset,mt,fu⟩
  have quiet : Span e sig (Quiet w e sig) i b j c :=
    ((first.map fun _ _ _ _ _ q => q.logged.1.1).trans (middle.map fun _ _ _ _ _ q => q.logged.1.1.1)).trans
      (final.map fun _ _ _ _ _ q => q.logged.1.1)
  rw [reset.ram] at fu
  have frame : Frame (StopOutside w) b.cpu.external c.cpu.external :=
    (stopFrame fail stack).trans ((fd.trans fu).mono fun _ hp => hp.1.1)
  have mem := mt.mem
  rw [reset.ram] at mem
  have endMem : Frame Inputs (stoppedView z).ram c.cpu.external := md.mem.trans mem
  have gpr : c.cpu.GPR = u.regs := mt.regs
  refine ⟨(firstDF.trans storeDF).trans lastDF,readyAfter h quiet post (stopTables h.cpu.world frame),unpostedThrough quiet h.dma idle,
    mt.pc.trans reset.pc,by rw [gpr]; exact reset.sp,by rw [gpr]; exact reset.base,
    ⟨_,stack.saved.clear.inputs endMem⟩,?_,?_,frame⟩
  · refine (endMem.load (a := 0x62a9d8) (n := 32) (by direct_guard [])).trans ?_
    exact read_back z.ram 0x62a9d8 0#32 (by decide) (by decide)
  · exact (endMem.load (a := 0x62a9dc) (n := 32) (by direct_guard [])).trans (stopCode fail stack)

theorem stopProgramKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (ip : b.cpu.RIP = 0x20944e)
    (base : b.cpu.GPR[3] = 0xa8000054) :
    Resume.PlanCost e sig (Kept (NicBar.Checked w e sig)) 3 i b (fun j c =>
      StringStep b c ∧ NicBar.Ready w e c ∧ c.cpu.RIP = 0x209462 ∧ c.cpu.GPR = b.cpu.GPR ∧
      c.nic.dev = {resetting := true} ∧
      regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000 ∧
      Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external ∧
      ∃ k a, ResetWrite w e sig 0x209454 i b k a ∧
        NicAdmin.ResetPost w e sig .resetting 0x209462 k a j c) :=
  barPlan (stopProgram he h idle ip base) h.cpu.world h.cpu.free
    (by unfold PC.skip; rw [ip]; decide) (by rw [ip]; decide)

theorem waitFromResetBootKept (h : AtReset w e b a) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (Kept (StopStep w e sig)) 6 i a
      (fun j c => StringStep a c ∧ AtWait w e b c ∧
        ∃ l t, ResetWrite w e sig 0x209454 i a l t ∧ Span e sig NicAdmin.Silent l t j c ∧
          Span e sig (RunIngress.BootCheck e sig) l t j c) := by
  have bar := stopProgramKept (i := i) (sig := sig) he h.ready h.idle h.pc h.base
  refine (bar.map (Q := Kept (StopStep w e sig)) fun _ _ _ _ _ u => u.relabel (.inr u.logged.1)).bind (m := 3) ?_
  rintro k d ⟨barDF,ready,ip,regs,reset,addr,mem,l,t,cmd,config⟩
  have stack : d.cpu.GPR[4] = 0x123fe70 := by rw [regs,h.sp]
  have call := (guarded (i := k) (sig := sig) he ready.toReady
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.stopWait (x := view d) ip stack).direction).history
  refine (call.map (Q := Kept (StopStep w e sig)) fun _ _ _ _ _ u => u.relabel (.inl (.guard u.logged.1))).weaken ?_
  rintro j c ⟨path,_,callDF,live,x,atCall,mt,stable⟩
  have quiet : Span e sig (Quiet w e sig) k d j c := path.map fun _ _ _ _ _ q => q.logged.1.1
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

theorem toWaitBootKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x208ed0)
    (sp : b.cpu.GPR[4] = 0x123fe90) (down : memLoad b.cpu.external 0x62a9d8 32 = 0) :
    Resume.PlanCost e sig (Kept (StopStep w e sig)) (failureCount (view b) + 14) i b
      (fun j c => StringStep b c ∧ AtWait w e b c ∧ BootThroughReset w e sig i b j c) := by
  have pre := (toResetKept (i := i) (sig := sig) he h idle pc sp down).history
  refine (pre.map (Q := Kept (StopStep w e sig)) fun _ _ _ _ _ u => u.relabel (.inl u.logged.1)).bind (m := 6) ?_
  rintro k a ⟨path,_,firstDF,atReset⟩
  refine (waitFromResetBootKept atReset (i := k) (sig := sig) he).weaken ?_
  rintro j c ⟨lastDF,post,l,t,write,silent,boot⟩
  exact ⟨firstDF.trans lastDF,post,k,a,l,t,path.map (fun _ _ _ _ _ q => q.logged.1),write,silent,boot⟩

end Kernel.Proofs.Direct.NetRun.Early
