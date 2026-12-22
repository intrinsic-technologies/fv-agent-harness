import Kernel.Proofs.HighCopyIngressNetRxService
import Kernel.Proofs.HighCopyIngressNetRxIdle
import Kernel.Proofs.EgressRunPassive

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Direct.IngressFilter (tcpLoopPCs roundPCs callPCs validPCs verdictPCs guardPCs seedPCs
  tcpFoldPCs finishPCs)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i k h : Nat} {o : StepObs} {f : ByteArray}
  {pkt : RxCompletion} {live : List RxCompletion} {pc : Addr} {ps : List Addr}

omit [Kernel.Proofs.NetworkConfig] in
theorem rxLoopOther (n : Nat) : FsRun.lm.rxCopyEntryPc ∉ tcpLoopPCs n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n+2 =>
      intro hit
      rw [tcpLoopPCs,List.mem_append] at hit
      exact hit.elim (by decide : FsRun.lm.rxCopyEntryPc ∉ roundPCs) (ih n (by omega))

omit [Kernel.Proofs.NetworkConfig] in
theorem rxFilterOther (n : Nat) : FsRun.lm.rxCopyEntryPc ∉ callPCs n := by
  unfold callPCs
  split
  · unfold validPCs verdictPCs
    intro hit
    simp only [List.mem_append] at hit
    rcases hit with bad | (bad | bad | bad | bad) | bad
    · exact (by decide : FsRun.lm.rxCopyEntryPc ∉ guardPCs) bad
    · exact (by decide : FsRun.lm.rxCopyEntryPc ∉ seedPCs) bad
    · exact (by decide : FsRun.lm.rxCopyEntryPc ∉ [0x20772a,0x20772e,0x207734]) bad
    · exact rxLoopOther _ bad
    · exact (by decide : FsRun.lm.rxCopyEntryPc ∉ tcpFoldPCs) bad
    · exact (by decide : FsRun.lm.rxCopyEntryPc ∉ finishPCs) bad
  · decide

theorem RxFilterCursor.other (cur : RxFilterCursor w e sig b i d h pkt live f (pc :: ps) k a) :
    a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  obtain ⟨pre,eq⟩ := cur.suffix
  intro hit
  apply rxFilterOther f.size
  rw [eq,← hit,cur.run.erase.current.1]
  exact List.mem_append_right _ List.mem_cons_self

theorem RxFilterTick.other (s : RxFilterTick w e sig b i d h pkt live f k a c o) :
    a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  cases s with
  | issue cur _ _ | enter cur _ _ => exact cur.other
  | leave _ p _ => rw [p.trip.delivery.rip]; decide

def RxMiss (e : PlatformEnv) (sig : SignalSchedule) (k : Nat) (a : PlatformState) : Prop :=
  ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) a) → ¬ RxProtected p

theorem rxPauseMiss (s : KernelInterruption w e sig k a c o) : RxMiss e sig k a := by
  intro p v mem protectedBytes
  cases s with
  | enter t =>
    have hit := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
      (by decide) (by decide) t.trip.delivery.stores p v mem
    rw [InterruptFrame.inside] at hit
    unfold RxProtected Direct.NetRun.BudgetBytes Window at protectedBytes
    omega
  | leave t =>
    rw [t.trip.restore.stores] at mem
    contradiction

theorem RxFilterTick.miss (s : RxFilterTick w e sig b i d h pkt live f k a c o) :
    RxMiss e sig k a := by
  cases s with
  | issue _ issued _ =>
    obtain ⟨_,_,wit,_,none⟩ := issued.site
    obtain ⟨_,bus,_⟩ := wit.bus
    intro p v hit
    rw [bus.log,none] at hit
    contradiction
  | enter _ p _ => exact rxPauseMiss (.enter p)
  | leave _ p _ => exact rxPauseMiss (.leave p)

theorem RxSqTick.miss (s : RxSqTick w e sig k a c o) : RxMiss e sig k a := by
  cases s.site with
  | issue wit _ safe =>
    obtain ⟨_,bus,_⟩ := wit.bus
    intro p v hit hp
    rw [bus.log] at hit
    have ring : NicBar.RxRing p := Classical.byContradiction ((safe _).2 p v hit)
    change 0x1606000 ≤ p.toNat ∧ p.toNat < 0x1607000 at ring
    unfold RxProtected Direct.NetRun.BudgetBytes Window at hp
    omega
  | enter _ p => exact rxPauseMiss (.enter p)
  | leave _ p => exact rxPauseMiss (.leave p)

theorem RxBellTick.miss (s : RxBellTick w e sig b h pkt live k a c o) : RxMiss e sig k a := by
  cases s with
  | issue _ _ _ _ done =>
    obtain ⟨_,issue,_⟩ := done.bus
    intro p v hit hp
    rw [done.stores] at hit
    obtain ⟨l,len,rfl,_⟩ := (BusMemory.entry_iff (NicBar.ptr Reg.rxSqDb) p
      ((NicBar.Source.reg 1).value (view a)) v).mp hit
    have lo := issue.word.lo
    have hi := issue.word.hi
    change l < 4 at len
    unfold RxProtected Direct.NetRun.BudgetBytes Window at hp
    rw [addr_sum _ _ (by omega)] at hp
    omega
  | enter _ p => exact rxPauseMiss (.enter p)
  | leave _ p => exact rxPauseMiss (.leave p)

theorem RxBellTick.other (s : RxBellTick w e sig b h pkt live k a c o) :
    a.cpu.RIP ≠ FsRun.lm.rxCopyEntryPc := by
  cases s with
  | issue ip _ _ _ _ | enter ip _ => rw [ip]; decide
  | leave _ p => rw [p.trip.delivery.rip]; decide

def RxEvents (a : PlatformState) (o : StepObs) : Prop :=
  ∀ ev ∈ o.mmioWrites, ev.offset = Reg.rxSqDb ∧ a.cpu.RIP = FsRun.lm.rxDoorbellPc

omit [Kernel.Proofs.NetworkConfig] in
theorem RxEvents.empty (no : o.mmioWrites = []) : RxEvents a o := by
  intro _ hit
  rw [no] at hit
  contradiction

omit [Kernel.Proofs.NetworkConfig] in
theorem RxEvents.passive (ev : RxEvents a o) : EgressRun.Passive o.mmioWrites :=
  fun u hu => (ev u hu).1

theorem RxBellTick.events (s : RxBellTick w e sig b h pkt live k a c o) : RxEvents a o := by
  cases s with
  | issue ip _ _ _ done =>
    intro ev hit
    rw [done.trigger (by decide)] at hit
    split at hit
    · contradiction
    · rw [List.mem_singleton.mp hit]
      exact ⟨rfl,ip⟩
  | enter _ p => exact .empty (KernelInterruption.enter p).live.quiet.2.2
  | leave _ p => exact .empty (KernelInterruption.leave p).live.quiet.2.2

end Kernel.Proofs.Direct.SlotModel.NetRow
