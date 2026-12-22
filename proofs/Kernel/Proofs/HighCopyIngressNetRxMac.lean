import Kernel.Proofs.HighCopyIngressNetRxWords

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Direct.SlotModel.SysTransition.Driver.Framed (Prefix)
open Direct.NicAdmin.Mac (pause noStores)
open Direct.RunMac (BeforeStore)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k h : Nat} {o : StepObs} {x : View}
  {pkt : RxCompletion} {live : List RxCompletion} {f : ByteArray}
  {va cap : Addr} {m : Ram}

theorem RxFilterTick.before (tick : RxFilterTick w e sig b i d h pkt live f k a c o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  cases tick with
  | issue _ issued ok =>
    obtain ⟨_,_,wit,_,none⟩ := issued.site
    obtain ⟨_,bus,_⟩ := wit.bus
    have no := bus.log
    rw [none] at no
    exact noStores ok.kernel.replays no
  | enter _ p _ => exact pause (.enter p)
  | leave _ p _ => exact pause (.leave p)

theorem RxCopyTick.before (tick : RxCopyTick w e sig b j h pkt live va cap m k a c o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  apply BeforeStore.high tick.visit.1.trace.trace.replays
  intro p v hit
  apply Classical.byContradiction
  intro low
  obtain ⟨_,_,access,_⟩ := tick.visit.1.trace.journal hit
    (by unfold StackOnly.Workspace; omega) (by rw [InterruptFrame.inside]; omega)
  have := UserState.slot_high (userByteAddress_in_slot access)
  omega

theorem RxSqTick.before (tick : RxSqTick w e sig k a c o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  have log := tick.secure.kernel.trace.replays
  cases tick.site with
  | issue wit _ safe =>
    apply BeforeStore.high log
    obtain ⟨_,bus,_⟩ := wit.bus
    rw [bus.log]
    intro p v hit
    have ring : NicBar.RxRing p := Classical.byContradiction ((safe _).2 p v hit)
    change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at ring
    omega
  | enter _ p => exact pause (.enter p)
  | leave _ p => exact pause (.leave p)

theorem RxBellTick.before (tick : RxBellTick w e sig b h pkt live k a c o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  cases tick with
  | issue _ _ _ _ done =>
    obtain ⟨_,issue,_⟩ := done.bus
    apply BeforeStore.high (.realizes issue.step issue.raw)
    rw [done.stores]
    intro p v hit
    obtain ⟨l,len,rfl,_⟩ := (BusMemory.entry_iff (NicBar.ptr Reg.rxSqDb) p
      ((NicBar.Source.reg 1).value (view a)) v).mp hit
    have lo := issue.word.lo
    have hi := issue.word.hi
    change l < 4 at len
    rw [addr_sum _ _ (by omega)]
    omega
  | enter _ p => exact pause (.enter p)
  | leave _ p => exact pause (.leave p)

theorem rxGuardedBefore (cpu : RunService.GuardedCpu w e sig k a c o)
    (step : Assembly.Slice.StrongTick w e sig b k a c o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  rcases step.1.2 with ⟨quiet,_⟩ | adopted
  · exact quiet
  exact ⟨cpu.log,adopted.protect,adopted.untouched,cpu.skip⟩

theorem rxLeafBefore (leaf : RxLeaf w e sig k a c o) :
    BeforeStore e (raiseSignal (sig k) a) :=
  (NicAdmin.Mac.ordinary leaf.1.1.kernel leaf.1.1.safe).1

theorem RxProbeTick.before (tick : RxProbeTick w e sig b k a c o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  rcases tick with leaf | load
  · exact rxLeafBefore leaf
  exact rxGuardedBefore load.passive.guarded load.passive.strong

theorem RxHitTick.before (tick : RxHitTick w e sig b j h pkt live x k a c o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  rcases tick with probe | ⟨_,_,_,filter|leaf⟩ | ⟨_,(leaf|copy)|((leaf|sq)|bell)⟩
  · exact RxProbeTick.before probe
  · exact filter.before
  · exact rxLeafBefore leaf
  · exact rxLeafBefore leaf
  · exact copy.before
  · exact rxLeafBefore leaf
  · exact sq.before
  · exact bell.before

theorem RxCallTick.before (hw : valid w) (tick : RxCallTick w e sig b j k a c o) :
    BeforeStore e (raiseSignal (sig k) a) := by
  rcases tick with ⟨pre,_⟩|⟨leaf,_⟩|⟨_,⟨probe,_⟩|⟨_,leaf|⟨_,_,hit⟩⟩⟩
  · have q := Prefix.passive (b := b) hw pre
    exact rxGuardedBefore q.1 q.2.1
  · exact rxLeafBefore leaf
  · exact RxProbeTick.before probe
  · exact rxLeafBefore leaf
  · exact RxHitTick.before hit

theorem RxCallTick.flag (hb : Booted pin w e b)
    (edge : Edge e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k))
    (tick : RxCallTick w e sig b j k (traceWith e sig b k) (traceWith e sig b (k+1))
      (obsWith e sig b k)) :
    ramReadU32 (traceWith e sig b (k+1)).cpu.external MacLog.flag =
      ramReadU32 (traceWith e sig b k).cpu.external MacLog.flag := by
  have log := RxCallTick.before hb.1 tick
  obtain ⟨t,step,eq,_⟩ := retired_iff.mp edge
  obtain ⟨m,ret,fr⟩ := RunService.cpu_frame (D := fun p => ∃ u, p = MacLog.flagAddr u)
    log.cpu (by rintro _ v mem ⟨u,rfl⟩; exact log.skip.flag u v mem)
  rw [eq]
  refine (DmaRun.online_flag (DmaRun.config hb sig k).1 e t).trans ?_
  rw [Option.some.inj (step.ram.symm.trans ret)]
  exact MacLog.flag_frame fun u => fr _ ⟨u,rfl⟩

end Kernel.Proofs.Direct.SlotModel.NetRow
