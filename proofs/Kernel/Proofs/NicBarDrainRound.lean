import Kernel.Proofs.NicBarAckDecision

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (counter)
open EntryRestore.Handoff (StringStep)
open Ack (Settled)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Loop (p stop down next : Addr) (op : UInt8) (old : Fin 32) : Prop where
  which : op = 0xc3 ∨ op = 0xc0
  keep : old.val ∉ 1 :: changed op
  scan : ∃ pc more, Header.Route p pc more stop op ∧ Counter p more stop
  tail : ∃ exit test dst, Ack.Code stop exit old (counter op) dst ∧
    Ack.Decision exit test down next

omit [Kernel.Proofs.NetworkConfig] in
theorem poll : Loop 0x2091e9 0x20926f 0x20928d 0x2092b0 0xc3 0 :=
  ⟨.inl rfl,by decide,⟨_,_,Header.firstRoute,first⟩,
    ⟨_,_,_,Ack.first,Ack.firstDecision⟩⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem drain : Loop 0x209331 0x2093c6 0x208ed0 0x2093e8 0xc0 3 :=
  ⟨.inr rfl,by decide,⟨_,_,Header.secondRoute,second⟩,
    ⟨_,_,_,Ack.second,Ack.secondDecision⟩⟩

structure Start (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start : Nat) (p : Addr) (op : UInt8) (old : Fin 32)
    (h : Nat) (up : Bool) (i : Nat) (x : PlatformState) : Prop where
  ready : Ready w e x
  pc : x.cpu.RIP = p
  bp : x.cpu.GPR[5] = 0x123ffd0
  base : x.cpu.GPR[15] = BitVec.ofNat 64 enaAenqBase
  bar : x.cpu.GPR[14] = 0xa8000040
  oldHead : x.cpu.GPR[old].toNat = h
  head : x.cpu.GPR[counter op].toNat = h
  count : x.cpu.GPR[1] = 16
  active : x.nic.dev.resetting = false
  groups : x.nic.dev.ctrl.groups ≠ 0 ∨ x.nic.dev.ctrl.disabled = true
  settled : Settled e sig b start h up i x

def stable (w : InitialWorld) (p : Addr) := outside w p ∧ ¬ NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w p

structure Round (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start : Nat) (down next : Addr) (op : UInt8)
    (h i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  ready : Ready w e y
  keep : KeepsRegs [0,1,2,3,6,7,8,9] x.cpu.GPR y.cpu.GPR
  frame : Frame (stable w) x.cpu.external y.cpu.external
  string : StringStep x y
  cfg : y.nic.cfg = x.nic.cfg
  same : persistent y.nic.dev = persistent x.nic.dev
  mem : Frame adminMemory x.cpu.external y.cpu.external
  edges : Span e sig ControlEdge i x j y
  writes : Span e sig (fun _ _ _ r => DrainWrites r) i x j y
  rx : RunService.BootRx e sig b i x → RunService.BootRx e sig b j y
  result : y.cpu.RIP = 0x208ed0 ∨
    ∃ q level, h ≤ q ∧ q ≤ h+16 ∧ y.cpu.GPR[counter op].toNat = q ∧
      Settled e sig b start q level j y ∧ y.cpu.RIP = if word y = 0 then down else next

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {p stop down next exit : Addr} {op : UInt8} {old : Fin 32} {dst : BitVec 3}
  {b x y z a : PlatformState} {start h q i j k l : Nat} {up level : Bool}

theorem Start.entry (pre : Start w e sig b start p op old h up i x) :
    Entry w e sig b start p op 16 h up i x :=
  ⟨pre.ready,⟨pre.pc,pre.bp,pre.head,pre.base,pre.settled.state⟩,
    pre.count,pre.settled.toSaved⟩

theorem Loop.kept (code : Loop p stop down next op old)
    (scan : Scan w e sig op i x k z) (sites : Ack.Code stop exit old (counter op) dst)
    (send : Ack.Complete w e sig b start exit (counter op) dst h q level k z l a)
    (jump : Ack.Branch w e sig down next l a j y) :
    KeepsRegs [0,1,2,3,6,7,8,9] x.cpu.GPR y.cpu.GPR := by
  rw [jump.regs]
  refine (scan.keep.mono ?_).trans (send.keep.mono ?_)
  · intro n hn
    have idx : (counter op).val = 0 ∨ (counter op).val = 3 := by
      rcases code.which with rfl|rfl <;> decide
    simp [changed] at hn ⊢
    omega
  · intro n hn
    have dstReg := sites.dstReg
    simp only [List.mem_singleton] at hn
    rw [hn]
    simp
    omega

theorem Loop.finish (code : Loop p stop down next op old)
    (pre : Start w e sig b start p op old h up i x)
    (scan : Scan w e sig op i x k z) (lo : h ≤ q) (hi : q ≤ h+16)
    (count : z.cpu.GPR[counter op].toNat = q) (saved : Saved e sig b start q level k z)
    (same : h = q → word z = word x) (sites : Ack.Code stop exit old (counter op) dst)
    (send : Ack.Complete w e sig b start exit (counter op) dst h q level k z l a)
    (jump : Ack.Branch w e sig down next l a j y) :
    Round w e sig b start down next op h i x j y := by
  have path := (send.saved.state.throughQuiet jump.path).1
  have run := send.control.trans path
  have before := scan.quiet.fold (fun t _ => i ≤ t) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  have writes := (scan.quiet.map (Q := fun _ _ _ r => DrainWrites r)
    (fun _ _ _ _ _ no => .inl no)).trans send.writes
  have frame : Frame (stable w) x.cpu.external a.cpu.external :=
    (scan.frame.mono (Q := stable w) (fun _ hp => hp.1)).trans
      (send.frame.mono fun _ hp => ⟨hp.1.1,hp.2⟩)
  refine ⟨jump.ready,code.kept scan sites send jump,frame.trans
    (jump.frame.mono fun _ hp => hp.1.1),scan.string.trans (send.string.trans jump.string),
    run.cfg.trans scan.cfg,run.same.trans scan.same,scan.mem.trans run.mem,
    scan.edges.trans run.edges,writes.trans (jump.path.map fun _ _ _ _ _ step => .inl step.tracked.quiet.2.2),
    fun rx => jump.toGroupSpan.rx (send.rx (scan.rx rx)),?_⟩
  rcases jump.pathOut with failure|⟨ok,rip⟩
  · exact .inl failure
  have paid := send.settled pre.settled saved before same (send.status.symm.trans ok)
  refine .inr ⟨q,level,lo,hi,?_,paid.quiet jump.toGroupSpan,rip⟩
  rw [jump.regs,send.count,count]

end Kernel.Proofs.Direct.NicBar.Drain
