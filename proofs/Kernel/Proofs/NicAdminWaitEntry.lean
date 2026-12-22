import Kernel.Proofs.NicAdminExchange
import Kernel.Proofs.EntryRestoreNicWaitEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Checked.Ena
open Kernel.Proofs.Direct.Service
open EntryRestore.Nic.Wait (Slot)
openEnaInternals
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i j k : Nat}
  {a b c : PlatformState} {r : ResetPhase} {s ret p : Addr} {m n : Ram}

def WaitKept (w : InitialWorld) (s p : Addr) :=
  Probe.Kept w p ∧ ¬ Window (s.toNat-96) 96 p

omit [Kernel.Proofs.NetworkConfig] in
theorem wait_frequency (hw : valid w) (hs : Slot s) (fr : Frame (WaitKept w s) m n) :
    NanoTime.mhz n = NanoTime.mhz m := by
  unfold NanoTime.mhz
  apply fr.load
  refine ⟨by decide,by decide,fun p l u => ?_⟩
  simp only [BitVec.reduceToNat] at l u
  refine ⟨⟨⟨Inputs.stable hw (NanoTime.mhz_input.2.2 p l u),?_⟩,?_⟩,?_⟩
  · intro bad
    unfold NicMemory at bad
    rw [nic_addr hw] at bad
    change DeviceSafe p at bad
    unfold DeviceSafe at bad
    omega
  · unfold Window
    omega
  · rcases hs with rfl | rfl <;> simp only [Window,BitVec.reduceToNat] <;> omega

omit [Kernel.Proofs.NetworkConfig] in
theorem wait_saved (hw : valid w) (hs : Slot s) (hp : Window (s-64).toNat 72 p) :
    Workspace p ∧ Probe.OutsideClock w (s-96) p := by
  have stack : Workspace p := by
    right; left
    rcases hs with rfl | rfl <;> simp [Window] at hp <;> omega
  refine ⟨stack,⟨⟨Inputs.stable hw (.inl stack),fun hit => Workspace.device hw hit stack⟩,?_⟩,?_⟩
  all_goals rcases hs with rfl | rfl <;> simp [Window] at hp ⊢ <;> omega

structure WaitStart (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (r : ResetPhase)
    (s ret : Addr) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : NicBar.Ready w e c
  pc : c.cpu.RIP = 0x209c60
  sp : (view c).regs[4] = s-72
  bp : (view c).regs[5] = s-8
  keep : KeepsRegs [0,1,2,4,5,6,15] b.cpu.GPR c.cpu.GPR
  saved : EntryRestore.Nic.Wait.Saved s ret b.cpu.GPR c.cpu.external
  idle : c.nic.dev = r.device
  ptr : regWord c.nic.cfg c.cpu.external Reg.mmioResp 8 = 0x1600000
  frame : Frame (WaitKept w s) b.cpu.external c.cpu.external
  silent : Span e sig Silent i b j c
  boot : Span e sig (RunIngress.BootCheck e sig) i b j c

theorem wait_start (he : EnvValid c6iMetalLayout e) (hs : Slot s)
    (h : NicBar.Ready w e b) (ip : b.cpu.RIP = 0x209c30) (sp : b.cpu.GPR[4] = s)
    (back : memLoad b.cpu.external s 64 = ret) (idle : b.nic.dev = r.device)
    (ptr : regWord b.nic.cfg b.cpu.external Reg.mmioResp 8 = 0x1600000)
    (nz : NanoTime.mhz b.cpu.external ≠ 0) :
    Resume.PlanCost e sig (ReadCheck w e sig) 32 i b (WaitStart w e sig r s ret i b) := by
  have cert := EntryRestore.Nic.Wait.prologue (x := view b) hs ip sp back nz
  have path := NicExec.followGuard (sig := sig) (i := i) he h.toReady cert
  refine (path.history.map (Q := ReadCheck w e sig) (fun _ _ _ _ _ chk => .inl chk)).weaken ?_
  rintro j c ⟨span,_,live,y,out,mt,fr⟩
  have quiet := span.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ chk => chk.1)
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
  refine ⟨ready_quiet h live quiet boot,mt.pc.trans out.pc,by rw [mt.regs,out.sp],
    by rw [mt.regs,out.bp],?_,out.saved.frame hs ?_,dev,?_,post,hist,
    RunIngress.BootCheck.phase idle quiet (fun h => h.tracked.quiet.2.2)⟩
  · change KeepsRegs _ _ (view c).regs
    rw [mt.regs]
    exact out.keep
  · exact mt.mem.mono fun _ hp => .inl (wait_saved h.cpu.world hs hp).1
  · rw [cfg,response_ptr_frame b.nic.cfg (resp.mono fun _ hp => .inr hp)]
    exact ptr

end Kernel.Proofs.Direct.NicAdmin
