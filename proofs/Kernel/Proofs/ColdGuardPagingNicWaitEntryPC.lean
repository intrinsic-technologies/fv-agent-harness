import Kernel.Proofs.ColdGuardPagingNicComparePC
import Kernel.Proofs.NicAdminWaitPlan
import Kernel.Proofs.EntryRestoreStringProbe

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open LoaderBoundary Kernel.Proofs.Checked.Ena Kernel.Proofs.Direct.Service
open EntryRestore.Nic
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i k n : Nat}
  {a b : PlatformState} {r : ResetPhase} {s ret ax : Addr}

theorem wait_startPC (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = 0x209c30) (sp : b.cpu.GPR[4] = s)
    (back : memLoad b.cpu.external s 64 = ret) (idle : b.nic.dev = r.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 32 i b
      (fun j c => StringStep b c ∧ WaitStart w e sig r s ret i b j c) := by
  have cert := (Direction.Checked.EntryRestore.Nic.Wait.prologue (x := view b) hs ip sp back nz).direction
  have path := StringStep.guarded (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).weaken ?_
  rintro j c ⟨span,_,fields,live,y,out,mt,fr⟩
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1.1)
  obtain ⟨dev,cfg,resp,hist⟩ := ResetPhase.quiet_span idle h.dma quiet
  have stack : Frame (WaitKept w s) b.cpu.external y.ram := out.frame.mono fun _ hp => hp.2
  have post := stack.trans (fr.mono fun _ hp => hp.1.1.1)
  have boot : Frame BootPT.area b.cpu.external c.cpu.external := by
    have f : Frame BootPT.area b.cpu.external y.ram := by
      apply out.frame.mono
      intro p hp
      unfold BootPT.area at hp
      rcases hs with rfl|rfl <;> simp only [Window,BitVec.reduceToNat] <;> omega
    exact f.trans (mt.mem.mono fun _ hp => Direct.Inputs.tables hp)
  refine ⟨fields,ready_quiet h live quiet boot,mt.pc.trans out.pc,by rw [mt.regs,out.sp],
    by rw [mt.regs,out.bp],?_,out.saved.frame hs ?_,dev,?_,post,hist,
    RunIngress.BootCheck.phase idle quiet (fun h => h.tracked.quiet.2.2)⟩
  · change KeepsRegs _ _ (view c).regs
    rw [mt.regs]
    exact out.keep
  · exact mt.mem.mono fun _ hp => .inl (wait_saved h.cpu.world hs hp).1
  · rw [cfg,response_ptr_frame b.nic.cfg (resp.mono fun _ hp => .inr hp)]
    exact ptr

theorem WaitSample.finishPC (sample : WaitSample w e sig r s ret i b k a)
    (he : EnvValid c6iMetalLayout e)
    (cert : PC.Guard n (view a)
      (KeepsDirection (view a) (Wait.Returned s ret b.cpu.GPR ax (view a))))
    (ok : ax.setWidth 32 ≠ 0 → a.nic.dev = r.device) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) n k a
      (fun j c => StringStep a c ∧ WaitReturn w e sig r s ret i b j c) := by
  have path := StringStep.guarded (sig := sig) (i := k) he sample.ready.toReady cert
  refine (path.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).weaken ?_
  rintro j c ⟨span,_,fields,live,y,out,mt,fr⟩
  rw [out.ram] at fr
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1.1)
  obtain ⟨q,phase,act⟩ := sample.active
  obtain ⟨after,stable,hist⟩ := act.quiet_span quiet
  have boot : Frame BootPT.area a.cpu.external c.cpu.external :=
    fr.mono fun _ hp => Inputs.stable sample.ready.cpu.world (waitTable hp)
  have eq : c.cpu.GPR = y.regs := mt.regs
  refine ⟨fields,ready_quiet sample.ready live quiet boot,mt.pc.trans out.pc,by rw [mt.regs,out.sp],
    by rw [eq]; exact out.keep,⟨q,phase,after⟩,?_,
    sample.frame.trans (fr.mono fun _ hp => hp.1.1.1),sample.silent.trans hist,
    sample.boot.trans (act.bootSpan quiet)⟩
  rw [phase] at stable
  intro nonzero
  rw [eq,out.ax] at nonzero
  exact stable (ok nonzero)

theorem enterWaitPC (r : ResetPhase) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = r.device) (ip : b.cpu.RIP = r.beforeWait) (sp : b.cpu.GPR[4] = 0x123fe90)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (PC.protect (NicAdmin.ReadCheck w e sig)) 3 i b
      (fun j c => StringStep b c ∧ WaitEntered w e sig r i b j c) := by
  have cert := (Direction.Checked.NicAdmin.ResetPhase.prepare (x := view b) r ip sp).direction
  have path := StringStep.guarded (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := PC.protect (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => ⟨.inl chk.1,chk.2⟩)).weaken ?_
  rintro j c ⟨span,_,fields,live,y,out,mt,fr⟩
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1.1)
  obtain ⟨dev,cfg,resp,hist⟩ := ResetPhase.quiet_span idle h.dma quiet
  have stack : Frame (fun p => ¬ Window 0x123fe88 8 p) b.cpu.external y.ram := by
    rw [out.ram]
    exact Frame.afterWrite _ _ _ (.refl _) (by decide) (fun _ hp lo hi => hp ⟨lo,hi⟩)
  have boot : Frame BootPT.area b.cpu.external c.cpu.external := by
    refine Frame.trans (stack.mono ?_) (mt.mem.mono fun _ hp => waitTable hp)
    intro p hp
    unfold BootPT.area at hp
    unfold Window
    omega
  have eq : c.cpu.GPR = y.regs := mt.regs
  refine ⟨fields,ready_quiet h live quiet boot,mt.pc.trans out.pc,by rw [eq]; exact out.sp,
    (mt.mem.load (a := 0x123fe88) (n := 64) (by direct_guard [])).trans out.back,
    by rw [eq]; exact out.args,by rw [eq]; exact out.regs,dev,?_,?_,hist,
    RunIngress.BootCheck.phase idle quiet (fun h => h.tracked.quiet.2.2)⟩
  · rw [cfg,response_ptr_frame b.nic.cfg (resp.mono fun _ hp => .inr hp)]
    exact ptr
  · refine Frame.trans (stack.mono ?_) (fr.mono fun _ hp => hp.1.1.1)
    intro p hp
    have away := hp.2
    unfold Window at *
    omega

end Kernel.Proofs.Direct.NicAdmin
