import Kernel.Proofs.NicExecDirectionStop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.LoaderBoundary.Direction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

boundary_direction NicExec.reportDown
boundary_direction NicExec.reportUp
end Kernel.Proofs.Direct.LoaderBoundary.Direction

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b₀ a b c : PlatformState} {i j : Nat} {r s : Regs}

theorem reportOnlinePC (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (h : Live.Ready w e b)
    (pc : b.cpu.RIP = 0x208ed0) (sp : b.cpu.GPR[4] = 0x123fe90)
    (status : Console.OnlineStatus (traceWith e sig b₀) (obsWith e sig b₀) i true)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 5 i b
      (fun j c => StringStep b c ∧ AtReport w e sig b₀ b r true 5 j c) := by
  have raised := status.published.1
  rw [pre.state] at raised
  have up : memLoad b.cpu.external 0x62a9d8 32 ≠ 0 := by
    rw [flagLoad,raised]
    decide
  exact reportAtPC he hb pre h (LoaderBoundary.Direction.Checked.NicExec.reportUp
    (x := view b) pc sp up) status saved bound (.refl _)

theorem AtExit.reportPC (out : AtExit w e sig i b j a)
    (he : EnvValid c6iMetalLayout e) (hb : Booted pin w e b₀)
    (pre : EgressRun.BeforeTx e sig b₀ i b) (sp : b.cpu.GPR[4] = 0x123fe70)
    (stop : StopSaved s b.cpu.external) (down : memLoad b.cpu.external 0x62a9d8 32 = 0)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 5 j a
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
  have cert := LoaderBoundary.Direction.Checked.NicExec.reportDown (x := view a) out.pc stack restore
  have plan := reportAtPC (a := b) he hb atA out.ready.toReady cert (statusOff atA.state off)
    saved' (by rw [count]; exact bound)
    (out.frame.mono fun _ hp => ⟨hp.1,hp.2.1⟩)
  change Resume.PlanCost e sig _ 5 j a (fun k c => StringStep a c ∧
    AtReport w e sig b₀ b r false (memLoad a.cpu.external 0x62a9dc 32) k c) at plan
  rw [code] at plan
  exact plan

theorem AtWait.resumeReportBootPC (start : AtWait w e b a)
    (out : NicAdmin.StopReturn w e sig i a j c) (he : EnvValid c6iMetalLayout e)
    (hb : Booted pin w e b₀) (pre : EgressRun.BeforeTx e sig b₀ i a)
    (saved : Saved r b.cpu.external) (bound : (memLoad b.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    Resume.Plan e sig (PC.protect (StopStep w e sig)) j c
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
  refine (toExitResetPC (i := j) (sig := sig) he out.ready tx.idle out.pc base out.success).bind ?_
  rintro l x ⟨retryDF,exit,reset,retry⟩
  have plan := exit.reportPC he hb tx out.sp restore off caller (by rw [tail]; exact bound)
  rw [code] at plan
  apply (plan.history.plan.map (Q := PC.protect (StopStep w e sig))
    (fun _ _ _ _ _ q => ⟨.inl (.guard q.1),q.2⟩)).weaken
  rintro k d ⟨path,_,reportDF,result⟩
  have quiet : Span e sig (Quiet w e sig) l x k d := path.map fun _ _ _ _ _ q => q.1.1
  obtain ⟨final,_,_,silent⟩ :=
    NicAdmin.ResetPhase.quiet_span (r := .resetting) reset exit.ready.dma quiet
  exact ⟨retryDF.trans reportDF,⟨result.live,result.pc,result.sp,result.ret,result.code,result.count,result.status,
    result.before,result.saved,(fr.mono fun _ hp => .inl hp).trans result.frame⟩,final,l,x,retry,silent,
    RunIngress.BootCheck.phase (r := .resetting) reset quiet (fun q => q.tracked.quiet.2.2)⟩

end Kernel.Proofs.Direct.NicExec
