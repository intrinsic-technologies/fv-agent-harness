import Kernel.Proofs.NicBarAck
import Kernel.Proofs.MacLogState

namespace Kernel.Proofs.Direct.NicBar
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena Kernel.Spec.Guarantees
open Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.World Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxHeartbeats 350000

def FlagZero (s : TraceStates) (k : Nat) : Prop :=
  ∀ t ≤ k, ramReadU32 (s t).cpu.external MacLog.flag = 0

structure Published (s : TraceStates) (k : Nat) : Prop where
  ring : (s k).cpu.CPL = 0
  pc : (s k).cpu.RIP = KernelLinkMap.pinned.onlinePublishPc
  next : (s (k+1)).cpu.RIP = KernelLinkMap.pinned.onlinePublishNextPc
  prior : FlagZero s k
  flag : ramReadU32 (s (k+1)).cpu.external MacLog.flag = 1

structure Consumed (s : TraceStates) (t p : Nat) : Prop where
  ring : (s t).cpu.CPL = 0
  site :
    ((s t).cpu.RIP = KernelLinkMap.pinned.aenqLinkUpStore1Pc ∧
      (s (t+1)).cpu.RIP = KernelLinkMap.pinned.aenqLinkUpStore1NextPc ∧
      (regRbx (s t).cpu).toNat = p) ∨
    ((s t).cpu.RIP = KernelLinkMap.pinned.aenqLinkUpStore2Pc ∧
      (s (t+1)).cpu.RIP = KernelLinkMap.pinned.aenqLinkUpStore2NextPc ∧
      (regRax (s t).cpu).toNat = p)
  base : regR15 (s t).cpu = BitVec.ofNat 64 enaAenqBase
  slot : (regRdi (s t).cpu).toNat = 64 * (p%16)
  bit : regRdx (s t).cpu = 1#64

structure EmptySample (s : TraceStates) (t h : Nat) : Prop where
  ring : (s t).cpu.CPL = 0
  pc : (s t).cpu.RIP = KernelLinkMap.pinned.aenqSamplePc
  next : (s (t+1)).cpu.RIP = KernelLinkMap.pinned.aenqSampleNextPc
  base : regR15 (s t).cpu = BitVec.ofNat 64 enaAenqBase
  index : (regRax (s t).cpu).toNat = h
  slot : (regRcx (s t).cpu).toNat = 64 * (h%16)
  phase : ramReadByte (s t).cpu.external (eventDst h + 4) &&& 1 = (h/16%2).toUInt8
  read : (regRcx (s (t+1)).cpu).toNat =
    (ramReadByte (s t).cpu.external (eventDst h + 4)).toNat
  stack : ∀ off < 4, c6iMetalLayout.bootTables.contains
    (regRbp (s t).cpu - 0x2c#64 + BitVec.ofNat 64 off)
  up : ramReadU32 (s t).cpu.external (regRbp (s t).cpu - 0x2c#64) = 1

structure EmptyBranch (s : TraceStates) (t h : Nat) : Prop where
  ring : (s t).cpu.CPL = 0
  pc : (s t).cpu.RIP = KernelLinkMap.pinned.aenqSampleBranchPc
  next : (s (t+1)).cpu.RIP = KernelLinkMap.pinned.onlinePublishPc
  ax : (regRax (s t).cpu).toNat = h/16%2
  cx : (regRcx (s t).cpu).toNat = h/16%2

variable {e : PlatformEnv} {sig : SignalSchedule}
  {b y : PlatformState} {d u p h c a sample branch start k : Nat}

theorem observedAtPublication
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start sample)
    (link : LinkThrough (traceWith e sig b) (obsWith e sig b) start u p h)
    (consume : Consumed (traceWith e sig b) c p)
    (ack : Acknowledged (traceWith e sig b) (obsWith e sig b) a h)
    (off : DisabledAt (traceWith e sig b) (obsWith e sig b) d sample)
    (empty : (traceWith e sig b sample).nic.dev.ctrl.produced = h)
    (credit : (traceWith e sig b sample).nic.dev.ctrl.credits = h+16)
    (clean : (traceWith e sig b sample).nic.dev.ctrl.failed = false)
    (load : EmptySample (traceWith e sig b) sample h)
    (test : EmptyBranch (traceWith e sig b) branch h)
    (uc : u < c) (ca : c < a) (as' : a < sample) (sb : sample < branch) (bi : branch < k)
    (cov : CoveredPrefix e sig b sample)
    (path : Span e sig (SampleStep e sig) sample (traceWith e sig b sample) (k+1) y)
    (write : Published (traceWith e sig b) k) :
    ObservedLinkUp (traceWith e sig b) (obsWith e sig b) (k+1) ∧
      Console.PendingHistory (traceWith e sig b) (obsWith e sig b) (k+1) := by
  obtain ⟨count,alive⟩ := link.sample history empty
  have paid := credit.trans (congrArg (· + 16) empty.symm)
  obtain ⟨disabled,tail⟩ := off.residual path rfl cov paid
    (alive sample (by omega) (Nat.le_refl _))
  have atD := disabled.since (d+1) (Nat.lt_succ_self _) disabled.lt
  have edge := link.event
  have idx := edge.index
  subst p
  subst h
  exact ⟨⟨d,u,c,a,sample,branch,k,off.lt,uc,ca,as',sb,bi,
    Nat.lt_succ_self _,off.was,atD.1,atD.2,disabled.since,
    ⟨edge.inc,edge.link,edge.journal,edge.group,edge.flags,edge.bit,count,
      consume.ring,consume.site,consume.base,consume.slot,consume.bit⟩,
    ack.ring,ack.pc,ack.event,alive,clean,paid,
    ⟨load.ring,load.pc,load.next,load.base,load.index,load.slot,load.phase,load.read,
      load.stack,load.up,test.ring,test.pc,test.next,test.ax,test.cx⟩,
    write.ring,write.pc,write.next,write.prior,write.flag,tail⟩,disabled.pending⟩

end Kernel.Proofs.Direct.NicBar
