import Kernel.Proofs.ConsoleRunLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console.Wait
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {i j k : Nat} {pc ret : Addr} {mask : UInt8}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {dest : Destination}
  {b₀ b a c : PlatformState}

def Outside (w : InitialWorld) (p : Addr) : Prop :=
  Resume.StableByte w p ∧ ¬ Window 0x123fd30 16 p

omit [Kernel.Proofs.NetworkConfig] in
theorem stack_stable (hw : valid w) (p : Addr) (hp : Window 0x123fd30 16 p) :
    Resume.StableByte w p := by
  apply Inputs.stable hw
  exact .inl (.inr (.inl (by unfold Window at hp; omega)))

omit [Kernel.Proofs.NetworkConfig] in
theorem bus_outside (p : Addr) (hp : BusArea p) : ¬ Window 0x123fd30 16 p := by
  unfold Window
  rcases hp with table | uart
  · unfold BootPT.area at table
    omega
  · change 0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000 at uart
    omega

structure Running (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (ret : Addr) (mask : UInt8) (i : Nat) (b : PlatformState)
    (j : Nat) (a : PlatformState) : Prop where
  pos : Position w e sig b₀ j a
  le : i ≤ j
  silent : Silent (obsWith e sig b₀) i j
  frame : Frame (Outside w) b.cpu.external a.cpu.external
  saved : Saved ret (view b).regs[5] a.cpu.external
  sp : (view a).regs[4] = 0x123fd30
  keep : KeepsRegs [1,2,4,5,6,8] (view b).regs (view a).regs
  loop : LoopAt 200000 mask (view a)

theorem beginCall (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (call : Call pc ret) (ip : (view b).pc = pc) (sp : (view b).regs[4] = 0x123fd40)
    (arg : (view b).regs[7].setWidth 8 = mask.toBitVec) :
    Resume.PlanCost e sig (ReportStep dest w e sig b₀) 8 i b
      (Running w e sig b₀ ret mask i b) := by
  have cert := start call ip sp arg
  have plan := pos.follow (dest := dest) he cert (by
    rintro y ⟨_,_,_,ram⟩
    rw [ram]
    exact (save_frame _ _ _).mono bus_outside)
  apply plan.weaken
  intro j a h
  obtain ⟨y,⟨loop,rsp,regs,ram⟩,mt,fr⟩ := h.final
  rw [ram] at fr
  refine ⟨h.pos,h.le,h.silent,?_,?_,?_,?_,?_⟩
  · exact ((save_frame _ _ _).mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  · exact (save_read _ _ _).frame (fr.mono (stack_stable pos.ready.cpu.world))
  · rw [mt.regs,rsp]
  · rw [mt.regs]; exact regs
  · refine ⟨mt.pc.trans loop.ip,?_,?_,?_,?_,?_⟩
    all_goals rw [mt.regs]
    · exact loop.count
    · exact loop.port
    · exact loop.one
    · exact loop.arg
    · exact loop.zero

structure Result (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b₀ : PlatformState) (ret : Addr) (mask : UInt8) (i : Nat) (b : PlatformState)
    (j : Nat) (c : PlatformState) : Prop where
  pos : Position w e sig b₀ j c
  le : i ≤ j
  silent : Silent (obsWith e sig b₀) i j
  frame : Frame (Outside w) b.cpu.external c.cpu.external
  pc : (view c).pc = ret
  sp : (view c).regs[4] = 0x123fd40
  base : (view c).regs[5] = (view b).regs[5]
  keep : KeepsRegs [0,1,2,4,5,6,8,9,10] (view b).regs (view c).regs
  value : (view c).regs[0] = 0 ∨ ((view c).regs[0] = 1 ∧
    uartReadyFor e (traceWith e sig b₀) (obsWith e sig b₀) j mask)

theorem run (he : EnvValid c6iMetalLayout e) (pos : Position w e sig b₀ i b)
    (call : Call pc ret) (ip : (view b).pc = pc) (sp : (view b).regs[4] = 0x123fd40)
    (arg : (view b).regs[7].setWidth 8 = mask.toBitVec) :
    Resume.PrefixPlan e sig (ReportStep dest w e sig b₀) i b
      (Result w e sig b₀ ret mask i b) := by
  apply (beginCall (dest := dest) he pos call ip sp arg).toPrefix.bind
  intro j a setup
  apply (spin (dest := dest) he setup.pos setup.loop (by decide) (by decide)).bind
  rintro k c ⟨pass,pc',value⟩
  have saved := setup.saved.frame (pass.frame.mono (stack_stable pos.ready.cpu.world))
  have rsp := (pass.keep 4 (by decide) (by decide)).trans setup.sp
  have cert := leave call pc' rsp saved
  have post := pass.pos.follow (dest := dest) he cert (by
    intro y hy
    rw [hy.ram]
    exact Frame.refl _)
  apply post.toPrefix.weaken
  intro l d done
  have frame := done.unchanged (fun _ hy => hy.ram)
  obtain ⟨y,out,mt,_⟩ := done.final
  refine ⟨done.pos,Nat.le_trans setup.le (Nat.le_trans pass.le done.le),
    setup.silent.trans (pass.silent.trans done.silent),
    setup.frame.trans ((pass.frame.trans frame).mono fun _ hp => hp.1),
    mt.pc.trans out.pc,?_,?_,?_,?_⟩
  · rw [mt.regs,out.sp]
  · rw [mt.regs,out.base]
  · rw [mt.regs]
    exact (setup.keep.mono (by simp)).trans
      ((pass.keep.mono (by simp)).trans (out.keep.mono (by simp)))
  · rw [mt.regs,out.keep 0 (by decide) (by decide)]
    exact value.imp_right fun pair => ⟨pair.1,done.ready pair.2⟩

end Kernel.Proofs.Direct.Console.Wait
