import Kernel.Proofs.FlowCertTransportEarlyStop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry NicExec
open EntryRestore.Handoff (StringStep)
open scoped Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.stopWaitResult
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.reportUp
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.reportDown

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c : PlatformState} {i j k n : Nat} {r s : Regs} {on : Bool} {v : BitVec 32}

theorem testWaitKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209471) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 2 i b
      (fun _ c => StringStep b c ∧ AfterTest w e b c) := by
  have test := guarded (i := i) (sig := sig) he h.toReady
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.stopWaitResult (x := view b) pc).direction
  refine test.history.weaken ?_
  rintro j c ⟨path,_,step,live,y,⟨ip,regs,ram⟩,mt,fr⟩
  have quiet : Span e sig (Quiet w e sig) i b j c := path.map fun _ _ _ _ _ q => q.logged.1.1
  rw [ram] at fr
  have frame : Frame (NicAdmin.Protected w) b.cpu.external c.cpu.external :=
    fr.mono fun _ hp => hp.1
  have tables := stopTables h.cpu.world (frame.mono fun _ hp => hp.1)
  exact ⟨step,readyAfter h quiet live tables,mt.pc.trans ip,mt.regs.trans regs,frame⟩

theorem reportPlanKept (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (cert : DirGuard 5 (view b) (Reporting (view b) v)) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 5 i b
      (fun _ c => StringStep b c ∧ ReportEntry w e b v c) := by
  apply (guarded (sig := sig) (i := i) he h cert.direction).weaken
  rintro j c ⟨step,live,y,out,mt,stable⟩
  have regs : c.cpu.GPR = y.regs := mt.regs
  have frame : Frame (fun p => Resume.StableByte w p ∧ ReportOutside p)
      b.cpu.external c.cpu.external :=
    (out.frame.mono fun _ hp => hp.2).trans (stable.mono fun _ hp => hp.1)
  refine ⟨step,live,mt.pc.trans out.pc,by rw [regs]; exact out.sp,
    (mt.mem.load (a := 0x123fe88) (n := 64) (by direct_guard [])).trans out.read,
    (mt.mem.load (a := 0x62a9dc) (n := 32) (by direct_guard [])).trans out.code,?_,?_,frame⟩
  · apply frame.load
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    simp only [BitVec.reduceToNat] at lo hi
    refine ⟨Inputs.stable h.cpu.world (by unfold Inputs Workspace; omega),?_⟩
    unfold ReportOutside Window
    omega
  · apply MacLog.flag_frame
    intro k
    apply frame
    refine ⟨Inputs.stable h.cpu.world (.inl (.inl (MacLog.flag_bss k))),?_⟩
    change ReportOutside (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 k.val)
    unfold ReportOutside Window
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega

theorem reportAtKept (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : Live.Ready w e b)
    (cert : DirGuard 5 (view b) (Reporting (view b) v))
    (status : Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i on)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11)
    (frame : Frame (NicExec.Preserved w) a.cpu.external b.cpu.external) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 5 i b
      (fun j c => StringStep b c ∧ AtReport w e sig b₀ a r on v j c) := by
  apply (reportPlanKept (sig := sig) (i := i) he h cert).history.weaken
  rintro j c ⟨path,_,step,entry⟩
  have calls : Span e sig (Guarded w e sig) i b j c := path.map fun _ _ _ _ _ q => q.logged.1
  have active := status.through pre.state pre.cover h.dma calls
    (fun _ _ _ _ _ q => Console.quiet_bar q.1) entry.flag
  exact ⟨step,entry.finish hb pre calls active saved bound frame⟩

theorem toExitResetKept (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x209471)
    (base : b.cpu.GPR[3] = 0xa8000054)
    (ok : b.cpu.GPR[0].setWidth 32 ≠ 0 → b.nic.dev = NicAdmin.ResetPhase.resetting.device) :
    Resume.Plan e sig (Kept (StopStep w e sig)) i b (fun j c =>
      StringStep b c ∧ AtExit w e sig i b j c ∧
      c.nic.dev = NicAdmin.ResetPhase.resetting.device ∧ RetryLog w e sig i b j c) := by
  have test := (testWaitKept (i := i) (sig := sig) he h pc).history.plan
  refine (test.map (Q := Kept (StopStep w e sig))
    fun _ _ _ _ _ q => q.relabel (.inl (.guard q.logged.1))).bind ?_
  rintro k a ⟨path,_,fields,post⟩
  have quiet : Span e sig (Quiet w e sig) i b k a := path.map fun _ _ _ _ _ q => q.logged.1.1
  have none : Span e sig EgressRun.QuietTx i b k a := quiet.map fun _ _ _ _ _ q => q.noTx
  have ip := post.pc
  split at ip
  · have retry := stopRetry (sig := sig) (i := k) he post.ready
      (unpostedThrough quiet h.dma idle) ip (by rw [post.regs,base])
    have step := barPlan retry post.ready.cpu.world post.ready.cpu.free
      (by unfold PC.skip; rw [ip]; decide) (by rw [ip]; decide)
    refine (step.map (Q := Kept (StopStep w e sig))
      fun _ _ _ _ _ u => u.relabel (.inr u.logged.1)).plan.weaken ?_
    rintro j c ⟨bar,out⟩
    exact ⟨fields.trans bar,⟨out.issued.ready,out.issued.pc,out.issued.regs.trans post.regs,
      post.frame.trans out.frame,none.trans out.noTx⟩,out.reset,.inr ⟨k,a,quiet,out⟩⟩
  next nz =>
    have reset := (NicAdmin.ResetPhase.quiet_span (r := .resetting) (ok nz) h.dma quiet).1
    exact .here ⟨fields,⟨post.ready,ip,post.regs,post.frame,none⟩,reset,.inl quiet⟩

theorem reportOnlineKept (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x208ed0) (sp : b.cpu.GPR[4] = 0x123fe90)
    (status : Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i true)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 5 i b
      (fun j c => StringStep b c ∧ AtReport w e sig b₀ b r true 5 j c) := by
  have raised := status.published.1
  rw [pre.state] at raised
  have up : memLoad b.cpu.external 0x62a9d8 32 ≠ 0 := by
    rw [flagLoad,raised]
    decide
  exact reportAtKept he hb pre h (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.reportUp
    (x := view b) pc sp up) status saved bound (.refl _)

theorem exitReportKept (out : AtExit w e sig i b j a)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (sp : b.cpu.GPR[4] = 0x123fe70)
    (stop : StopSaved s b.cpu.external) (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (Kept (Guarded w e sig)) 5 j a
      (fun k c => StringStep a c ∧ AtReport w e sig b₀ b r false
        (memLoad b.cpu.external 0x62a9dc 32) k c) := by
  have fr := out.workspace
  have restore := stop.frame (fr.mono (by
    intro p hp
    unfold Window at hp
    unfold Workspace
    omega))
  have saved' := saved.frame (fr.mono (by
    intro p hp
    unfold Window at hp
    unfold Workspace
    omega))
  have atA := pre.span hb out.noTx
  have off := (fr.load (a := 0x62a9d8) (n := 32) (by direct_guard [])).trans down
  have count := fr.load (a := 0x62a9e0) (n := 16) (by direct_guard [])
  have code := fr.load (a := 0x62a9dc) (n := 32) (by direct_guard [])
  have stack : a.cpu.GPR[4] = 0x123fe70 := by rw [out.regs,sp]
  have cert := Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicExec.reportDown (x := view a) out.pc stack restore
  have plan := reportAtKept (a := b) he hb atA out.ready.toReady cert (statusOff atA.state off)
    saved' (by rw [count]; exact bound)
    (out.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  change Resume.PlanCost e sig _ 5 j a (fun k c => StringStep a c ∧
    AtReport w e sig b₀ b r false (memLoad a.cpu.external 0x62a9dc 32) k c) at plan
  rw [code] at plan
  exact plan

theorem resumeReportBootKept (start : AtWait w e b a)
    (out : NicAdmin.StopReturn w e sig i a j c) (he : EnvValid c6iMetalLayout e)
    (hb : Booted pin w e b₀) (pre : EgressRun.BeforeTx e sig b₀ i a)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (Kept (StopStep w e sig)) j c
      (fun k d => StringStep c d ∧ AtReport w e sig b₀ b r false (failureCode (view b)) k d ∧
        d.nic.dev = NicAdmin.ResetPhase.resetting.device ∧
        ∃ l x, RetryLog w e sig j c l x ∧ Span e sig NicAdmin.Silent l x k d ∧
          Span e sig (RunIngress.BootCheck e sig) l x k d) := by
  have hw := out.ready.cpu.world
  have fr : Frame (AcrossWait w) b.cpu.external c.cpu.external :=
    (start.frame.mono fun _ hp => AcrossWait.stop hw hp).trans
      (out.frame.mono fun _ hp => AcrossWait.wait hw hp)
  obtain ⟨s,records⟩ := start.saved
  have restore := records.frame (out.frame.mono fun _ hp => waitSaved hw (.inl hp))
  have caller := saved.frame (fr.mono fun _ hp => .inr (.inl hp))
  have words : Frame (Window 0x62a9d8 8) a.cpu.external c.cpu.external :=
    out.frame.mono fun _ hp => waitSaved hw (.inr hp)
  have area : Inside (Window 0x62a9d8 8) 0x62a9d8 8 :=
    ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩
  have off := (words.load (a := 0x62a9d8) (n := 32) (area.sub 0 4 (by decide))).trans start.off
  have code := (words.load (a := 0x62a9dc) (n := 32) (area.sub 4 4 (by decide))).trans start.code
  have tail : memLoad c.cpu.external 0x62a9e0 16 = memLoad b.cpu.external 0x62a9e0 16 :=
    fr.load ⟨by decide,by decide,fun _ lo hi => .inr (.inr ⟨lo,hi⟩)⟩
  have tx := pre.span hb (out.silent.map fun _ _ _ _ _ q => noTxOfSilent q)
  have base := (out.regs 3 (by decide) (by decide)).trans start.base
  refine (toExitResetKept (i := j) (sig := sig) he out.ready tx.idle out.pc base out.success).bind ?_
  rintro l x ⟨retryDF,exit,reset,retry⟩
  have plan := exitReportKept exit he hb tx out.sp restore off caller (by rw [tail]; exact bound)
  rw [code] at plan
  apply (plan.history.plan.map (Q := Kept (StopStep w e sig))
    (fun _ _ _ _ _ q => q.relabel (.inl (.guard q.logged.1)))).weaken
  rintro k d ⟨path,_,reportDF,result⟩
  have quiet : Span e sig (Quiet w e sig) l x k d := path.map fun _ _ _ _ _ q => q.logged.1.1
  obtain ⟨final,_,_,silent⟩ :=
    NicAdmin.ResetPhase.quiet_span (r := .resetting) reset exit.ready.dma quiet
  exact ⟨retryDF.trans reportDF,⟨result.live,result.pc,result.sp,result.ret,result.code,result.count,result.status,
    result.before,result.saved,(fr.mono fun _ hp => .inl hp).trans result.frame⟩,final,l,x,retry,silent,
    RunIngress.BootCheck.phase (r := .resetting) reset quiet (fun q => q.tracked.quiet.2.2)⟩

end Kernel.Proofs.Direct.NetRun.Early
