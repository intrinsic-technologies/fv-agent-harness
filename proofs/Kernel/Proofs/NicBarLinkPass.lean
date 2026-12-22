import Kernel.Proofs.NicBarLinkEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkPoll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def stable (w : InitialWorld) (p : Addr) := protectedByte w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p

structure Pass (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  frame : Frame (stable w) x.cpu.external y.cpu.external
  string : StringStep x y
  cfg : y.nic.cfg = x.nic.cfg
  same : persistent y.nic.dev = persistent x.nic.dev
  mem : Frame adminMemory x.cpu.external y.cpu.external
  writes : Span e sig (fun _ _ _ r => DrainWrites r) i x j y
  rx : RunService.BootRx e sig b i x → RunService.BootRx e sig b j y

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z y : PlatformState} {start n h i j k : Nat} {up : Bool}
  {down next : Addr} {op : UInt8}

theorem Pass.trans (left : Pass w e sig b i x k z) (right : Pass w e sig b k z j y) :
    Pass w e sig b i x j y :=
  ⟨right.ready,left.frame.trans right.frame,left.string.trans right.string,
    right.cfg.trans left.cfg,right.same.trans left.same,left.mem.trans right.mem,
    left.writes.trans right.writes,fun rx => right.rx (left.rx rx)⟩

theorem Pass.part (part : Part w e sig i x j y) (state : EventState h up x) :
    Pass w e sig b i x j y := by
  have run := (state.throughQuiet part.path).1
  exact ⟨part.ready,part.frame.mono fun _ hp => hp.1,part.string,run.cfg,run.same,run.mem,
    part.path.map (fun _ _ _ _ _ step => .inl step.tracked.quiet.2.2),fun rx => part.rx rx⟩

theorem Pass.round (scan : Drain.Round w e sig b start down next op h i x j y) :
    Pass w e sig b i x j y :=
  ⟨scan.ready,scan.frame.mono (fun _ hp => ⟨⟨hp.1.1,hp.1.2.2.2.2⟩,hp.2⟩),scan.string,
    scan.cfg,scan.same,scan.mem,scan.writes,scan.rx⟩

theorem Pass.retry (ret : Retried w e sig n i x j y) (state : EventState h up x) :
    Pass w e sig b i x j y :=
  .part ⟨ret.ready,ret.frame.mono (fun _ hp => ⟨hp.1,hp.2.2.1⟩),ret.string,ret.path⟩ state

theorem Pass.frequency (out : Pass w e sig b i x j y) :
    NanoTime.mhz y.cpu.external = NanoTime.mhz x.cpu.external := by
  have hw := out.ready.cpu.world
  apply NanoTime.freq_frame
  apply out.frame.mono
  intro p hp
  have input : Inputs p := by grind [Inputs]
  exact ⟨protectedByte.data hw hp,regionOutside hw p (.inl (.inr (.inr input)))⟩

theorem Pass.admin (out : Pass w e sig b i x j y) (regs : AdminRegs x.nic.cfg x.cpu.external) :
    AdminRegs y.nic.cfg y.cpu.external := by
  rw [out.cfg]
  exact regs.keep (out.mem.mono fun _ => Or.inl)

theorem Pass.aenq (out : Pass w e sig b i x j y) (regs : AenqRegs x.nic.cfg x.cpu.external) :
    AenqRegs y.nic.cfg y.cpu.external := by
  rw [out.cfg]
  exact regs.keep (out.mem.mono fun _ => Or.inl)

theorem Pass.tx (out : Pass w e sig b i x j y) (hb : Booted pin w e b)
    (tx : EgressRun.BeforeTx e sig b i x) : EgressRun.BeforeTx e sig b j y := by
  apply tx.span hb
  apply out.writes.map
  intro _ _ _ o _ hit
  unfold EgressRun.QuietTx Tx.txDoorbellWrites
  rcases hit with quiet|⟨v,sent⟩
  · rw [quiet]; rfl
  · rw [sent]; rfl

end Kernel.Proofs.Direct.NicBar.LinkPoll
