import Kernel.Proofs.RunServiceSpan
import Kernel.Proofs.RunServiceRuntime
import Kernel.Proofs.HighCertScheduled
import Kernel.Proofs.HighCertJournal
import Kernel.Proofs.HighCopyTransport

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {e : PlatformEnv} {sig : SignalSchedule} {w : InitialWorld}
  {b x y : PlatformState} {k j h : Nat} {o : StepObs}
  {live : List RxCompletion} {c : RxCompletion}
  {K : Check} {D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {m : Ram} {slot : Fin 16} {va a : Addr} {n : Nat}

theorem Scheduled.inputs (a : Scheduled e sig b k x) (edge : Edge e sig k x y o)
    (ret : retiredMemory e (raiseSignal (sig k) x) = some m)
    (targets : ∀ {t}, BusStep e (raiseSignal (sig k) x) t →
      DmaRun.ServiceTargets (raiseSignal (sig k) x).nic.cfg (raiseSignal (sig k) x).nic.dev
        t.external.ram (e.nicInput (raiseSignal (sig k) x).stepNum)) :
    Frame DmaRun.InputByte m y.cpu.external := by
  obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
  rw [← Option.some.inj (bus.ram.symm.trans ret)]
  have dma : (raiseSignal (sig k) x).nic.cfg.dma = c6iMetalLayout.nicDma := by
    rw [(raised_fields _ _).1,a.dma]
  exact (DmaRun.service_inputs dma (targets bus)
    (e.rxFrames (raiseSignal (sig k) x).stepNum)).2

theorem Running.policy
    (steps : ∀ {i u z obs}, K i u z obs → Edge e sig i u z obs ∧ Preserves e sig i u z obs)
    (footprint : ∀ p, HighCert.Held D p → DmaRun.InputByte p ∨ ∃ d ∈ live, Held d p) :
    HighCert.Policy e sig K D (Active e sig b h live) := by
  intro k x y o inv step
  obtain ⟨edge,safe⟩ := steps step
  obtain ⟨next,keep⟩ := inv.edge edge safe
  refine ⟨next,?_⟩
  intro r ret p hp
  rcases footprint p hp with host | ⟨d,used,hit⟩
  · exact inv.scheduled.inputs edge ret (inv.stepTargets edge safe) p host
  · obtain ⟨m,eq,fr⟩ := safe.cpu
    rw [← Option.some.inj (eq.symm.trans ret)]
    exact (keep d used p hit).trans (fr p hit.region).symm

private theorem Preserves.ofWrites (idle : o.mmioWrites = [])
    (replay : MacLog.Replays e (raiseSignal (sig k) x))
    (seen : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) x) →
      RxRegion p ∨ AqRegion p ∨ NicBar.ConfigBytes p → J p v)
    (away : ∀ p v, J p v → ¬ RxRegion p)
    (ctrl : ∀ p v, J p v → ¬ AqRegion p ∧ ¬ NicBar.ConfigBytes p) :
    Preserves e sig k x y o := by
  have miss : ∀ p v, (p,v) ∈ storesAt e (raiseSignal (sig k) x) →
      ¬ (RxRegion p ∨ AqRegion p ∨ NicBar.ConfigBytes p) := by
    intro p v mem region
    have wr := seen p v mem region
    exact region.elim (away p v wr) fun h => h.elim (ctrl p v wr).1 (ctrl p v wr).2
  obtain ⟨m,ret,fr⟩ := cpu_frame replay miss
  exact .ofFrame idle ret (fr.mono fun _ => Or.inl) (fr.mono fun _ h => .inr (.inr h))
    (fun _ => fr.mono fun _ h => .inr (.inl h))

theorem Preserves.logged (idle : o.mmioWrites = [])
    (replay : MacLog.Replays e (raiseSignal (sig k) x))
    (log : HighCopy.Logged J (storesAt e (raiseSignal (sig k) x)))
    (away : ∀ p v, J p v → ¬ RxRegion p)
    (ctrl : ∀ p v, J p v → ¬ AqRegion p ∧ ¬ NicBar.ConfigBytes p) :
    Preserves e sig k x y o := by
  refine .ofWrites idle replay ?_ away ctrl
  intro p v mem region
  unfold RxRegion AqRegion NicBar.ConfigBytes Window at region
  apply log p v mem
  · intro work
    have := work.bounds
    omega
  · rw [InterruptFrame.inside]
    omega

theorem rxLog_away (p : Addr) (v : UInt8) (log : HighCopy.RxLog m slot va a n p v) :
    ¬ RxRegion p := by
  obtain ⟨_,_,mapped,_⟩ := log
  have lo := Nat.le_trans (c6iMetalLayout_slotBounds slot).1 (userByteAddress_in_slot mapped).1
  unfold RxRegion
  omega

theorem txLog_away (low : 0x1620000 ≤ a.toNat) (high : a.toNat+n ≤ 0x1630000)
    (p : Addr) (v : UInt8) (log : HighCopy.TxLog m slot va a n p v) : ¬ RxRegion p := by
  obtain ⟨i,hi,rfl,_⟩ := log
  unfold RxRegion bump
  rw [addr_sum _ _ (by omega)]
  omega

theorem rxLog_ctrl (p : Addr) (v : UInt8) (log : HighCopy.RxLog m slot va a n p v) :
    ¬ AqRegion p ∧ ¬ NicBar.ConfigBytes p := by
  obtain ⟨_,_,mapped,_⟩ := log
  have lo := Nat.le_trans (c6iMetalLayout_slotBounds slot).1 (userByteAddress_in_slot mapped).1
  unfold AqRegion NicBar.ConfigBytes Window
  omega

theorem txLog_ctrl (low : 0x1620000 ≤ a.toNat) (high : a.toNat+n ≤ 0x1630000)
    (p : Addr) (v : UInt8) (log : HighCopy.TxLog m slot va a n p v) :
    ¬ AqRegion p ∧ ¬ NicBar.ConfigBytes p := by
  obtain ⟨i,hi,rfl,_⟩ := log
  unfold AqRegion NicBar.ConfigBytes Window bump
  rw [addr_sum _ _ (by omega)]
  omega

end Kernel.Proofs.Direct.RunService
