import Kernel.Proofs.FlowCertTransportEarlyExchange
import Kernel.Proofs.ColdGuardPagingNicWaitPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun.Early
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicAdmin Kernel.Proofs.Checked.Ena Kernel.Proofs.Direct.Service
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

open LoaderBoundary (KeepsDirection)
open EntryRestore.Nic

early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.EntryRestore.Nic.Wait.prologue
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.ResetPhase.prepare
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.EntryRestore.Nic.Wait.success
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.EntryRestore.Nic.Wait.failure
early_guard_full Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.ResetPhase.branch

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k n : Nat}
  {a b c : PlatformState} {r : ResetPhase} {s ret ax : Addr}

theorem wait_startKept (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = 0x209c30) (sp : b.cpu.GPR[4] = s)
    (back : memLoad b.cpu.external s 64 = ret) (idle : b.nic.dev = r.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 32 i b
      (fun j c => StringStep b c ∧ WaitStart w e sig r s ret i b j c) := by
  have cert := (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.EntryRestore.Nic.Wait.prologue (x := view b) hs ip sp back nz).direction
  have path := guarded (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inl chk.logged.1))).weaken ?_
  rintro j c ⟨span,_,fields,live,y,out,mt,fr⟩
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.logged.1.1)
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

theorem finishSampleKept (sample : WaitSample w e sig r s ret i b k a)
    (he : EnvValid c6iMetalLayout e)
    (cert : Guard n (view a)
      (KeepsDirection (view a) (Wait.Returned s ret b.cpu.GPR ax (view a))))
    (ok : ax.setWidth 32 ≠ 0 → a.nic.dev = r.device) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) n k a
      (fun j c => StringStep a c ∧ WaitReturn w e sig r s ret i b j c) := by
  have path := guarded (sig := sig) (i := k) he sample.ready.toReady cert
  refine (path.history.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inl chk.logged.1))).weaken ?_
  rintro j c ⟨span,_,fields,live,y,out,mt,fr⟩
  rw [out.ram] at fr
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.logged.1.1)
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

theorem enterWaitKept (r : ResetPhase) (he : EnvValid c6iMetalLayout e) (h : NicBar.Ready w e b)
    (idle : b.nic.dev = r.device) (ip : b.cpu.RIP = r.beforeWait) (sp : b.cpu.GPR[4] = 0x123fe90)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000) :
    Resume.PlanCost e sig (Kept (NicAdmin.ReadCheck w e sig)) 3 i b
      (fun j c => StringStep b c ∧ WaitEntered w e sig r i b j c) := by
  have cert := (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.ResetPhase.prepare (x := view b) r ip sp).direction
  have path := guarded (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := Kept (NicAdmin.ReadCheck w e sig))
    (fun _ _ _ _ _ chk => chk.relabel (.inl chk.logged.1))).weaken ?_
  rintro j c ⟨span,_,fields,live,y,out,mt,fr⟩
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.logged.1.1)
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

theorem exitSampleKept (sample : WaitSample w e sig r s ret i b k a)
    (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (low : ret.toNat < 2^30) (args : Expected r b.cpu.GPR) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) k a
      (fun j c => StringStep a c ∧ WaitReturn w e sig r s ret i b j c) := by
  rcases sample.sample with ⟨value,ready⟩|dead
  · have live : (view a).regs[1].setWidth 32 ≠ 0xffffffff := by
      change a.cpu.GPR[1].setWidth 32 ≠ 0xffffffff
      rw [value]
      split <;> decide
    have bits : (view a).regs[1].setWidth 32 &&& b.cpu.GPR[7].setWidth 32 =
        b.cpu.GPR[6].setWidth 32 := by
      change a.cpu.GPR[1].setWidth 32 &&& _ = _
      rw [value]
      exact args
    exact (finishSampleKept sample he
      (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.EntryRestore.Nic.Wait.success (x := view a) hs low sample.pc sample.sp
      sample.bp sample.saved sample.keep live bits).direction (fun _ => ready)).plan
  · have sentinel : (view a).regs[1].setWidth 32 = 0xffffffff := by
      change a.cpu.GPR[1].setWidth 32 = 0xffffffff
      rw [dead]; rfl
    exact (finishSampleKept sample he
      (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.EntryRestore.Nic.Wait.failure (x := view a) hs low sample.pc sample.sp
      sample.saved sample.keep sentinel).direction (fun bad => False.elim (bad rfl))).plan

theorem checkedWaitKept (call : WaitEntered w e sig r i b k a)
    (he : EnvValid c6iMetalLayout e) (step : StringStep b c)
    (out : WaitReturn w e sig r 0x123fe88 r.returnTo k a j c) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) j c
      (fun l d => StringStep b d ∧ WaitChecked w e sig r i b l d ∧ ∃ q : Probe, q.Active d) := by
  obtain ⟨q,phase,act⟩ := out.active
  refine (compareKept (i := j) (sig := sig) he out.ready act
    (Local.Kernel.Proofs.Direct.LoaderBoundary.Direction.Checked.NicAdmin.ResetPhase.branch (x := view c) r out.pc).direction).plan.weaken ?_
  rintro l d ⟨third,cmp⟩
  refine ⟨step.trans third,⟨⟨cmp.ready,by rw [cmp.regs]; exact out.sp,?_,?_,
    (call.silent.trans out.silent).trans cmp.silent,
    (call.boot.trans out.boot).trans cmp.boot⟩,
    cmp.active.pending_empty,cmp.active.poll.address,cmp.active.armed,?_,⟨q,cmp.active⟩⟩,q,cmp.active⟩
  · rw [cmp.regs]
    exact (call.regs.mono (by simp)).trans (out.regs.mono (by simp))
  · refine call.frame.trans (Frame.trans (out.frame.mono ?_) (cmp.frame.mono fun _ hp => hp.1.1.1))
    intro p hp
    refine ⟨hp.1,?_⟩
    change ¬ Window 0x123fe28 96 p
    have away := hp.2
    unfold Window at *
    omega
  · have dest : d.cpu.RIP = r.afterWait c.cpu.GPR := cmp.pc
    unfold ResetPhase.afterWait at dest
    split at dest
    · exact .inr dest
    · rename_i ok
      have same := cmp.keep
      rw [phase] at same
      exact .inl ⟨dest,same (out.success ok)⟩

theorem wait_sampleKept (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = 0x209c30) (sp : b.cpu.GPR[4] = s)
    (back : memLoad b.cpu.external s 64 = ret) (idle : b.nic.dev = r.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ WaitSample w e sig r s ret i b j c) := by
  refine (wait_startKept (sig := sig) (i := i) he hs h ip sp back idle ptr nz).plan.bind ?_
  rintro k a ⟨first,start⟩
  have stack : (view a).regs[4] = s-96+24 := by
    rw [start.sp]
    rcases hs with rfl|rfl <;> decide
  have lo : 0x1220000 ≤ (s-96).toNat := by rcases hs with rfl|rfl <;> decide
  have hi : (s-96).toNat+24 ≤ 0x123fff8 := by rcases hs with rfl|rfl <;> decide
  have freq : NanoTime.mhz a.cpu.external ≠ 0 := by
    rw [wait_frequency h.cpu.world hs start.frame]; exact nz
  exact (probe_statusKept (i := k) (sig := sig) r he lo hi start.ready start.idle
    start.pc stack start.ptr freq).weaken fun out => ⟨first.trans out.1,start.sample hs out.2⟩

theorem wait_statusKept (he : EnvValid c6iMetalLayout e) (hs : Wait.Slot s)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = 0x209c30) (sp : b.cpu.GPR[4] = s)
    (back : memLoad b.cpu.external s 64 = ret) (low : ret.toNat < 2^30)
    (args : Expected r b.cpu.GPR) (idle : b.nic.dev = r.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.Plan e sig (Kept (NicAdmin.ReadCheck w e sig)) i b
      (fun j c => StringStep b c ∧ WaitReturn w e sig r s ret i b j c) :=
  (wait_sampleKept he hs h ip sp back idle ptr nz).bind fun sample =>
    (exitSampleKept sample.2 he hs low args).weaken fun out => ⟨sample.1.trans out.1,out.2⟩

end Kernel.Proofs.Direct.NetRun.Early
