import Kernel.Proofs.NicAdminSubmitFirst
import Kernel.Proofs.EntryRestoreStringClock
import Kernel.Proofs.NicExecCounters

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {pc s a ret p : Addr} {i j h : Nat} {cmd : ByteArray}

omit [Kernel.Proofs.NetworkConfig] in
theorem Slot.clock (hs : Slot s) :
    0x1220000 ≤ (s-96).toNat ∧ (s-96).toNat+24 ≤ 0x123fff8 ∧ s-72 = s-96+24 := by
  rcases hs with rfl | rfl | rfl <;> decide

def ClockKept (w : InitialWorld) (s p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window (s-96).toNat 24 p

omit [Kernel.Proofs.NetworkConfig] in
theorem ClockKept.tables (hw : valid w) (hs : Slot s) (hp : BootPT.area p) : ClockKept w s p := by
  have lo := hs.clock.1
  have hi := hs.clock.2.1
  refine ⟨Inputs.stable hw (Inputs.tables hp),?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

structure Clocked (w : InitialWorld) (e : PlatformEnv) (s ret : Addr)
    (x y : PlatformState) : Prop where
  ready : NicBar.Ready w e y
  pc : y.cpu.RIP = ret
  keep : KeepsRegs [0,1,2,6] x.cpu.GPR y.cpu.GPR
  strings : StringStep x y
  frame : Frame (ClockKept w s) x.cpu.external y.cpu.external
  sample : ∃ tick : Addr, y.cpu.GPR[0] = NanoTime.nanos (tick - NanoTime.boot x.cpu.external)
    (NanoTime.mhz x.cpu.external)

theorem Clocked.frequency (out : Clocked w e s ret x y) (hs : Slot s) :
    NanoTime.mhz y.cpu.external = NanoTime.mhz x.cpu.external := by
  have lo := hs.clock.1
  unfold NanoTime.mhz
  apply Frame.load out.frame
  refine ⟨by decide,by decide,fun p l u => ?_⟩
  refine ⟨Inputs.stable out.ready.cpu.world (NanoTime.mhz_input.2.2 p l u),?_⟩
  simp only [BitVec.reduceToNat] at u
  unfold Window
  omega

theorem clockCall (site : NanoTime.Invocation pc ret) (ok : (pc == 0x202310) = false)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x) (hs : Slot s)
    (ip : x.cpu.RIP = pc) (sp : x.cpu.GPR[4] = s-(72 : Addr)) (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 19 i x
      (fun _ y => Clocked w e s ret x y) := by
  have checked := LoaderBoundary.Direction.Checked.NanoTime.invocation site ok
  have cert := LoaderBoundary.Direction.Checked.NanoTime.guarded (x := view x)
    (s := s-96) checked ip (sp.trans hs.clock.2.2) hs.clock.1 hs.clock.2.1 nz
  have plan := StringStep.guarded (sig := sig) (i := i) he ready.toReady cert.direction
  apply (plan.history.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ step => ⟨.inl step.1,step.2⟩)).weaken
  rintro j y ⟨path,_,str,post,u,⟨tick,out⟩,mt,fr⟩
  have quiet := path.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ step => step.1.1)
  have frame : Frame (ClockKept w s) x.cpu.external y.cpu.external :=
    (out.frame.mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area x.cpu.external y.cpu.external :=
    frame.mono (fun _ => ClockKept.tables ready.cpu.world hs)
  have eq : y.cpu.GPR = u.regs := mt.regs
  exact ⟨ready_quiet ready post quiet tables,mt.pc.trans out.pc,
    by rw [eq]; exact out.regs,str,frame,tick,by rw [eq]; exact out.ax⟩

theorem Signalled.clock (out : Signalled w e sig s a ret h cmd i b j x)
    (he : EnvValid c6iMetalLayout e) (hs : Slot s) (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 19 j x
      (fun _ y => Clocked w e s 0x209e1b x y) := by
  obtain ⟨_,_,_,_,bell,_,_,sent⟩ := out.atBell
  have sp : x.cpu.GPR[4] = s-(72 : Addr) := by
    rw [sent.regs,bell.keep 4 (by decide) (by decide),bell.pre.sp]
  exact clockCall NanoTime.site209e16 rfl he sent.ready hs sent.pc sp nz

theorem retryClock (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (hs : Slot s) (ip : x.cpu.RIP = 0x209e5c) (sp : x.cpu.GPR[4] = s-(72 : Addr))
    (nz : NanoTime.mhz x.cpu.external ≠ 0) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 19 i x
      (fun _ y => Clocked w e s 0x209e61 x y) :=
  clockCall NanoTime.site209e5c rfl he ready hs ip sp nz

end Kernel.Proofs.Direct.NicAdmin.Submit
