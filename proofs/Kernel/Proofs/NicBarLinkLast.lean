import Kernel.Proofs.NicBarLinkLoop

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDrain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open LinkPoll (Pass)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

structure Begin (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start d h : Nat) (up : Bool) (i : Nat) (x : PlatformState) : Prop where
  ready : Ready w e x
  pc : x.cpu.RIP = 0x209331
  bp : x.cpu.GPR[5] = 0x123ffd0
  base : x.cpu.GPR[15] = 0x1607000
  bar : x.cpu.GPR[14] = 0xa8000040
  old : x.cpu.GPR[3].toNat = h
  head : x.cpu.GPR[0].toNat = h
  count : x.cpu.GPR[1] = 16
  bound : h ≤ 16*LinkPoll.limit
  settled : Ack.Settled e sig b start h up i x
  disabled : DisabledAt (traceWith e sig b) (obsWith e sig b) d i
  rx : RunService.BootRx e sig b i x

structure Checked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (start d : Nat) (i : Nat) (x : PlatformState) (j : Nat)
    (y : PlatformState) : Prop extends Pass w e sig b i x j y where
  keep : KeepsRegs [0,1,2,3,6,7,8,9] x.cpu.GPR y.cpu.GPR
  result : y.cpu.RIP = 0x208ed0 ∨ (y.cpu.RIP = 0x209407 ∧
    ∃ k z q, Pass w e sig b i x k z ∧ Ack.Settled e sig b start q true k z ∧
      Ack.Confirmed e sig b start q k ∧ DisabledAt (traceWith e sig b) (obsWith e sig b) d k ∧
      Empty.Result w e sig q k z j y)

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x z y : PlatformState} {start d h q i j k : Nat} {up : Bool}

theorem Begin.entry (pre : Begin w e sig b start d h up i x) :
    Drain.Start w e sig b start 0x209331 0xc0 3 h up i x := by
  obtain ⟨_,run⟩ := pre.rx.active
  have off := pre.disabled.now.off
  rw [pre.settled.actual] at off
  exact ⟨pre.ready,pre.pc,pre.bp,pre.base,pre.bar,pre.old,pre.head,pre.count,
    run.enabled.1,.inr off,pre.settled⟩

theorem emptyPass (out : Empty.Result w e sig q k z j y) (state : EventState q true z) :
    Pass w e sig b k z j y := by
  have run := (out.control state).1
  obtain ⟨_,_,read,test⟩ := out.path
  obtain ⟨_,_,before,load⟩ := read.path
  have no := (Drain.Kept.ordinary before).trans
    ((Drain.Kept.load load).trans (Drain.Kept.ordinary test.toGroupSpan))
  exact ⟨out.ready,out.frame.mono fun _ hp => hp.1.1,out.string,run.cfg,run.same,run.mem,
    no.quiet.map (fun _ _ _ _ _ step => .inl step),fun rx => out.rx rx⟩

theorem plan (he : EnvValid c6iMetalLayout e) (pre : Begin w e sig b start d h up i x) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Checked w e sig b start d i x) := by
  have bound := pre.bound
  unfold LinkPoll.limit at bound
  apply (Drain.drain.plan he pre.entry (by omega)).bind
  intro k z scan
  have first := Pass.round scan
  rcases scan.last pre.entry with failure|⟨q,_,_,atTest,now,confirmed⟩
  · exact .here ⟨first,scan.keep,.inl failure⟩
  apply (Empty.plan (sig := sig) (i := k) he scan.ready atTest).plan.weaken
  intro j y test
  refine ⟨first.trans (emptyPass test now.state),
    scan.keep.trans (test.keep.mono (by intro t ht; simp at ht ⊢; omega)),?_⟩
  rcases test.pc with failed|ok
  · exact .inl failed
  exact .inr ⟨ok,k,z,q,first,now,confirmed,scan.disabled pre.entry pre.disabled,test⟩

end Kernel.Proofs.Direct.NicBar.LinkDrain
