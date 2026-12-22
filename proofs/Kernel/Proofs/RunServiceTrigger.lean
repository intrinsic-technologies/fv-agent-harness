import Kernel.Proofs.RunServiceSpan
import Kernel.Proofs.FlowCertAdminRead
import Kernel.Proofs.FlowCertFeature
import Kernel.Proofs.DmaRunDoorView
import Kernel.Proofs.DmaRunTeardownWire

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {k h : Nat} {o : StepObs} {off : Nat} {v : BitVec 32} {live : List RxCompletion}

private theorem Scheduled.storeEvent (a : Scheduled e sig b k x) (edge : Edge e sig k x y o)
    (store : retiredMemory e (raiseSignal (sig k) x) = some (NicBar.store x.cpu.external off v))
    (hit : off ∈ triggers) (safe : off ≠ Reg.devCtl ∧ off ≠ Reg.rxSqDb ∧ off ≠ Reg.mmioRead)
    (cmd : off = Reg.aqDb → CommandAt x.nic.dev.adminHead
      (NicBar.store x.cpu.external off v) v.toNat.toUInt32.toNat) :
    Preserves e sig k x y o := by
  have bar := store_dma x.cpu.external (Service.Shadow.trigger_bound hit).1 v
  have event : ∀ ev ∈ o.mmioWrites, ev = ⟨off,v.toNat.toUInt32⟩ := by
    obtain ⟨t,bus,rfl,rfl⟩ := retired_iff.mp edge
    change ∀ ev ∈ barEvents (raiseSignal (sig k) x).nic.cfg t.external.ram, _
    rw [(raised_fields _ _).1,Option.some.inj (bus.ram.symm.trans store),
      NicBar.events_store a.armed.events hit]
    intro ev mem
    split at mem
    · contradiction
    · exact List.mem_singleton.mp mem
  refine ⟨?_,⟨_,store,bar.mono fun _ hp => region_dma hp⟩,
    ⟨?_,_,store,(NicBar.control_store _ _ (EgressRun.trigger_other hit)).mono fun _ => Or.inl⟩,
    ?_,?_,?_⟩
  · intro ev mem
    rw [event ev mem]
    exact ⟨safe.1,safe.2.1⟩
  · intro ev mem
    rw [event ev mem]
    exact safe.1
  · intro ev mem
    rw [event ev mem]
    exact safe.2.2
  · intro ev mem eq m ret
    rw [event ev mem] at eq ⊢
    rw [Option.some.inj (ret.symm.trans store)]
    exact cmd eq
  · intro _ m ret
    rw [Option.some.inj (ret.symm.trans store)]
    exact bar.mono fun _ hp => aq_dma hp

theorem Scheduled.trigger (a : Scheduled e sig b k x) (edge : Edge e sig k x y o)
    (store : retiredMemory e (raiseSignal (sig k) x) = some (NicBar.store x.cpu.external off v))
    (hit : off ∈ triggers)
    (safe : off ≠ Reg.devCtl ∧ off ≠ Reg.rxSqDb ∧ off ≠ Reg.aqDb ∧ off ≠ Reg.mmioRead) :
    Preserves e sig k x y o :=
  a.storeEvent edge store hit ⟨safe.1,safe.2.1,safe.2.2.2⟩ fun eq => (safe.2.2.1 eq).elim

theorem Scheduled.publish (a : Scheduled e sig b k x) (edge : Edge e sig k x y o)
    (store : retiredMemory e (raiseSignal (sig k) x) = some (NicBar.store x.cpu.external Reg.aqDb v))
    (cmd : CommandAt x.nic.dev.adminHead (NicBar.store x.cpu.external Reg.aqDb v) v.toNat) :
    Preserves e sig k x y o := by
  refine a.storeEvent edge store (by decide) (by decide) fun _ => ?_
  have eq : v.toNat.toUInt32.toNat = v.toNat := by
    change v.toNat % 4294967296 = _
    exact Nat.mod_eq_of_lt v.isLt
  rwa [eq]

theorem Scheduled.disable (a : Scheduled e sig b k x) (edge : Edge e sig k x y o)
    (store : retiredMemory e (raiseSignal (sig k) x) =
      some (NicBar.store x.cpu.external Reg.aqDb 11))
    (head : x.nic.dev.adminHead = 10)
    (bytes : NicAdmin.AqBytes (NicBar.store x.cpu.external Reg.aqDb 11) 10
      (NicAdmin.wire 10 FlowCert.disableBytes)) :
    Preserves e sig k x y o := by
  apply a.publish edge store
  rw [head]
  obtain ⟨_,_,op,_,fid,_⟩ := FlowCert.disableFields
  exact ⟨by decide,_,bytes.read (by decide),.inl ⟨op,fid⟩⟩

theorem Scheduled.teardown (a : Scheduled e sig b k x) (edge : Edge e sig k x y o)
    (c : DestroyCommand)
    (store : retiredMemory e (raiseSignal (sig k) x) =
      some (NicBar.store x.cpu.external Reg.aqDb (BitVec.ofNat 32 (c.index+1))))
    (_empty : x.nic.dev.ctrl.adminTail = none) (head : x.nic.dev.adminHead = c.index)
    (owed : (DmaRun.post x.nic.dev c).owedDestroy x.nic.cfg x.cpu.external = some c) :
    Preserves e sig k x y o := by
  obtain ⟨cmd,rd,fields,_⟩ := DmaRun.destroy_read a.dma owed
  have legal : Allowed cmd := by
    cases c with
    | sq => exact .inr (.inl ⟨fields.1,fields.2.2⟩)
    | cq => exact .inr (.inr fields)
  have issue : CommandAt c.index x.cpu.external (c.index+1) :=
    ⟨by cases c <;> decide,cmd,rd,legal⟩
  apply a.publish edge store
  rw [head,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show c.index + 1 < 2^32 by cases c <;> decide)]
  exact issue.frame ((store_dma _ (by decide) _).mono fun _ hp => aq_dma hp)

theorem Active.adminEdge (a : Active e sig b h live k x) (edge : Edge e sig k x y o)
    (c : DestroyCommand)
    (store : retiredMemory e (raiseSignal (sig k) x) =
      some (NicBar.store x.cpu.external Reg.aqDb (BitVec.ofNat 32 (c.index+1))))
    (empty : x.nic.dev.ctrl.adminTail = none) (head : x.nic.dev.adminHead = c.index)
    (owed : (DmaRun.post x.nic.dev c).owedDestroy x.nic.cfg x.cpu.external = some c) :
    Active e sig b h live (k+1) y ∧ ∀ d ∈ live, Frame (Held d) x.cpu.external y.cpu.external :=
  a.edge edge (a.scheduled.teardown edge c store empty head owed)

end Kernel.Proofs.Direct.RunService
