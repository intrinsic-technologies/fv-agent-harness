import Kernel.Proofs.NicExecPosition
import Kernel.Proofs.NicAdminWait

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c d : PlatformState} {i j k : Nat} {r : Regs} {o : StepObs} {p : Addr}

def ShutdownStep (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun i b c o => StopStep w e sig i b c o ∨ NicAdmin.ReadCheck w e sig i b c o

theorem ShutdownStep.beforeConsole (h : ShutdownStep w e sig i b c o)
    (edge : Edge e sig i b c o) : BeforeConsole i b c o :=
  h.elim StopStep.beforeConsole fun check =>
    check.elim (fun g => g.1.beforeConsole) fun rest =>
      rest.elim (beforeFlow edge) fun dev => dev.elim beforeLoad beforeBar

def AcrossWait (w : InitialWorld) (p : Addr) :=
  Preserved w p ∨ Window 0x123ffa8 56 p ∨ Window 0x62a9e0 2 p

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossWait.protected (hw : valid w) (hp : AcrossWait w p) :
    NicAdmin.Protected w p := by
  rcases hp with keep | stack | count
  · exact ⟨keep.1,keep.2.1⟩
  · apply protectedOfWorkspace hw
    unfold Window at stack
    unfold Workspace
    omega
  · apply protectedOfWorkspace hw
    unfold Window at count
    unfold Workspace
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossWait.stop (hw : valid w) (hp : AcrossWait w p) : StopOutside w p := by
  refine ⟨hp.protected hw,?_⟩
  unfold AcrossWait Preserved Window at hp
  unfold Window
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem AcrossWait.wait (hw : valid w) (hp : AcrossWait w p) :
    NicAdmin.WaitKept w 0x123fe68 p := by
  refine ⟨⟨hp.protected hw,?_⟩,?_⟩
  all_goals
    unfold AcrossWait Preserved Window at hp
    unfold Window
    try simp only [BitVec.reduceToNat]
    omega

omit [Kernel.Proofs.NetworkConfig] in
theorem waitSaved (hw : valid w)
    (hp : Window 0x123fe78 24 p ∨ Window 0x62a9d8 8 p) :
    NicAdmin.WaitKept w 0x123fe68 p := by
  unfold Window at hp
  refine ⟨⟨protectedOfWorkspace hw ?_,?_⟩,?_⟩
  · unfold Workspace
    omega
  · unfold Window
    omega
  · unfold Window
    simp only [BitVec.reduceToNat]
    omega

theorem toExitPlan (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : EgressRun.Unposted b.nic.dev) (pc : b.cpu.RIP = 0x209471)
    (base : b.cpu.GPR[3] = 0xa8000054) :
    Resume.Plan e sig (StopStep w e sig) i b (AtExit w e sig i b) := by
  have test := (testWait (i := i) (sig := sig) he h pc).history.plan
  refine (test.map (Q := StopStep w e sig) fun _ _ _ _ _ q => .inl (.guard q)).bind ?_
  rintro k a ⟨path,_,post⟩
  have quiet : Span e sig (Quiet w e sig) i b k a := path.map fun _ _ _ _ _ q => q.1
  have none : Span e sig EgressRun.QuietTx i b k a := quiet.map fun _ _ _ _ _ q => q.noTx
  have ip := post.pc
  split at ip
  · have retry := stopRetry (sig := sig) (i := k) he post.ready
      (unpostedThrough quiet h.dma idle) ip (by rw [post.regs,base])
    refine (retry.map (Q := StopStep w e sig) fun _ _ _ _ _ u => .inr u).plan.weaken ?_
    intro j c out
    exact ⟨out.issued.ready,out.issued.pc,out.issued.regs.trans post.regs,
      post.frame.trans out.frame,none.trans out.noTx⟩
  · exact .here ⟨post.ready,ip,post.regs,post.frame,none⟩

theorem reportAfterWaitPlan {s : Regs} (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x209471) (base : b.cpu.GPR[3] = 0xa8000054)
    (sp : b.cpu.GPR[4] = 0x123fe70) (stop : StopSaved s b.cpu.external)
    (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (StopStep w e sig) i b
      (AtReport w e sig b₀ b r false (memLoad b.cpu.external 0x62a9dc 32)) := by
  refine (toExitPlan (i := i) (sig := sig) he h pre.idle pc base).bind ?_
  intro j a out
  exact (out.report he hb pre sp stop down saved bound).plan.map
    fun _ _ _ _ _ q => .inl (.guard q)

theorem AtWait.resumeReportPlan (start : AtWait w e b a)
    (out : NicAdmin.StopReturn w e sig i a j c) (he : EnvValid c6iMetalLayout e)
    (hb : Booted pin w e b₀) (pre : EgressRun.BeforeTx e sig b₀ i a)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (StopStep w e sig) j c
      (AtReport w e sig b₀ b r false (failureCode (view b))) := by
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
  have plan := reportAfterWaitPlan he hb tx out.ready out.pc base out.sp restore off caller
    (by rw [tail]; exact bound)
  rw [code] at plan
  apply plan.weaken
  intro k d result
  exact ⟨result.live,result.pc,result.sp,result.ret,result.code,result.count,result.status,
    result.before,result.saved,(fr.mono fun _ hp => .inl hp).trans result.frame⟩

theorem reportOfflinePlan (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : NicBar.Ready w e b)
    (pc : b.cpu.RIP = 0x208ed0) (sp : b.cpu.GPR[4] = 0x123fe90)
    (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) (saved : Saved r b.cpu.external)
    (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (ShutdownStep w e sig) i b
      (AtReport w e sig b₀ b r false (failureCode (view b))) := by
  have stop := (toWait (sig := sig) (i := i) he h pre.idle pc sp down).plan
  refine (stop.map (Q := ShutdownStep w e sig) fun _ _ _ _ _ q => .inl q).bind ?_
  rintro j a ⟨start,quiet⟩
  have args : NicAdmin.Expected .resetting a.cpu.GPR := by
    unfold NicAdmin.Expected
    rw [start.di,start.si]
    decide
  have wait : Resume.Plan e sig (NicAdmin.ReadCheck w e sig) j a
      (NicAdmin.StopReturn w e sig j a) :=
    NicAdmin.wait_status (i := j) (sig := sig) he (.inl rfl) start.ready start.pc start.sp
      start.ret (by decide) args start.reset start.response (start.frequency nz)
  refine (wait.map (Q := ShutdownStep w e sig) fun _ _ _ _ _ q => .inr q).bind ?_
  intro k c out
  exact (start.resumeReportPlan out he hb (pre.span hb quiet) saved bound).map
    fun _ _ _ _ _ q => .inl q

end Kernel.Proofs.Direct.NicExec
