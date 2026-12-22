import Kernel.Proofs.HighCertKernel
import Kernel.Proofs.SlotModelTrapPlan

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
variable {a b c d : PlatformState} {o r : StepObs} {z : Bool} {p : Addr}

theorem replayPresent (edge : Edge e sig i b c o)
    (rep : MacLog.Replays e (raiseSignal (sig i) b)) : Backing b.cpu.external c.cpu.external := by
  intro p hp
  obtain ⟨m,ret,hm⟩ := rep
  obtain ⟨_,_,eq,_,_,_,journal,_⟩ := cpu_retirement edge
  rw [← journal,Option.some.inj (eq.symm.trans ret),Service.replay_byte]
  cases Service.lastStore o.deviceJournal p with
  | some => rfl
  | none =>
    unfold MacLog.Journal at hm
    rw [hm,(raised_fields (sig i) b).2.2.2.2.1]
    exact replayBacking _ _ _ hp

variable [Kernel.Proofs.NetworkConfig]

theorem trapStores (h : Trap.Interruption w e sig i b c o) (p : Addr) (v : UInt8)
    (mem : (p,v) ∈ storesAt e (raiseSignal (sig i) b)) :
    NmiFrameBytes awsInterruptProfile p := by
  cases h with
  | enter trip =>
    have hf := trip.trip.delivery.stores.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) mem)
    obtain ⟨j,hj,hp⟩ := List.mem_map.mp hf
    have bound := List.mem_range.mp hj
    change BitVec.ofNat 64 (0x1208fd8 + j) = p at hp
    rw [← hp,InterruptFrame.inside,addr_nat (by omega)]
    omega
  | leave trip =>
    rw [trip.trip.restore.stores] at mem
    exact (List.not_mem_nil mem).elim

theorem trapReady (trip : Trap.Pause z w e sig i b d c o r) (h : Ready w e b) :
    Ready w e c ∧ Backing b.cpu.external c.cpu.external ∧
    Matches (fun _ => False) (view b) (view c) := by
  have keep : Backing b.cpu.external c.cpu.external :=
    fun p hp => replayPresent trip.trip.leave trip.leaveReplays p
      (replayPresent trip.trip.enter trip.enterReplays p hp)
  obtain ⟨kept,res⟩ := Kept.resume h.toReady trip.ready trip.trip trip.mx
  refine ⟨⟨trip.ready,?_,fun p hp => keep _ (h.aperture p hp)⟩,keep,
    res.pc,res.regs,res.flags,trip.trip.restore.frame.mono ?_⟩
  · rw [kept.root]
    exact h.root.frame kept.tables
  · exact fun _ hp => hp.stable h.world (fun _ => id)

theorem trapFrame (h : Trap.Interruption w e sig i b c o) :
    Frame (Resume.StableByte w) b.cpu.external c.cpu.external := by
  cases h with
  | enter trip =>
    have pre := RunNmi.enter_frame e (raiseSignal (sig i) b)
    rw [(raised_fields (sig i) b).2.2.2.2.1] at pre
    exact (pre.mono fun _ hp => hp.1).trans (trip.enter.frame.mono fun _ hp => hp.2)
  | @leave _ k _ _ _ _ _ trip =>
    have fr := trip.leave.frame
    unfold RunNmi.restoreCpu at fr
    rw [RunNmi.kernelLeave_bus] at fr
    change Frame _ (raiseSignal (sig (k+1)) b).cpu.external _ at fr
    rw [(raised_fields (sig (k+1)) b).2.2.2.2.1] at fr
    exact fr.mono fun _ hp => hp.2

theorem trapWorld (h : Trap.Interruption w e sig i b c o) : valid w := by
  cases h with
  | enter trip => exact trip.before.world
  | leave trip => exact trip.before.world

theorem trapDescriptors (h : Trap.Interruption w e sig i b c o) :
    Frame Descriptors.Area b.cpu.external c.cpu.external :=
  (trapFrame h).mono fun _ hp => ⟨hp.off_nmi,fun dma => hp.off_nic (trapWorld h)
    (nicAsyncDmaMemory_subset_nicMemory (trapWorld h).1.nicMmioBaseValid dma)⟩

theorem trapKept (h : Trap.Interruption w e sig i b c o) : Kept b c := by
  have fr : Frame Protected b.cpu.external c.cpu.external :=
    (trapFrame h).mono fun _ hp => Direct.Inputs.stable (trapWorld h) (Direct.Inputs.tables hp.1)
  cases h with
  | enter trip =>
    refine (Kept.raise b (sig i)).trans ⟨?_,?_⟩
    · rw [trip.enter.cpu]
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rw [(raised_fields (sig i) b).2.2.2.2.1]
      exact fr
  | @leave z k _ _ _ _ _ trip =>
    refine (Kept.raise b (sig (k+1))).trans ⟨?_,?_⟩
    · rw [trip.leave.cpu]
      cases z <;> exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
        rfl,rfl,rfl,rfl,rfl,rfl⟩
    · rw [(raised_fields (sig (k+1)) b).2.2.2.2.1]
      exact fr

end Kernel.Proofs.Direct.SlotModel.HighCert
