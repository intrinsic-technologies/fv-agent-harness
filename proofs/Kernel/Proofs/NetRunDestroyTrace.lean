import Kernel.Proofs.NetRunDestroy
import Kernel.Proofs.NicBar

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NetRun

open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

variable {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
  {sig : SignalSchedule} {r k : Nat} {t : BusCpu}

omit [Kernel.Proofs.NetworkConfig] in
theorem doorbell {off : Nat} {v : BitVec 32}
    (step : BusStep e (steppedWith e sig b r) t)
    (armed : barEvents (traceWith e sig b r).nic.cfg (traceWith e sig b r).cpu.external = [])
    (hit : off ∈ triggers)
    (write : t.external.ram = NicBar.store (traceWith e sig b r).cpu.external off v)
    (sent : v.toNat.toUInt32 ≠ sentinel) :
    (obsWith e sig b r).mmioWrites = [⟨off,v.toNat.toUInt32⟩] := by
  rw [(next_trace (b₀ := b) (sig := sig) (k := r) step.retire).2.1]
  change barEvents (raiseSignal (sig r) (traceWith e sig b r)).nic.cfg t.external.ram = _
  rw [(raised_fields _ _).1,write,NicBar.events_store armed hit,ite_eq_right sent]

omit [Kernel.Proofs.NetworkConfig] in
theorem bar_preserves {m : Ram} {off : Nat} (bound : off + 4 ≤ 0x2000)
    (v : BitVec 32) : Frame DmaRun.InputByte m (NicBar.store m off v) := by
  intro p hp
  have low : p.toNat < 0x1a00000 := by unfold DmaRun.InputByte at hp; omega
  apply memStore_getElem?_of_ne
  intro i hi eq
  have h := congrArg BitVec.toNat eq
  rw [← BitVec.ofNat_add,addr_nat (by omega)] at h
  omega

namespace Destroy

variable {c : DestroyCommand} {s : TraceStates} {o : TraceEvents}

theorem submitted (boot : Booted pin w e b) (step : BusStep e (steppedWith e sig b r) t)
    (armed : barEvents (traceWith e sig b r).nic.cfg (traceWith e sig b r).cpu.external = [])
    (ip : (traceWith e sig b r).cpu.RIP = 0x209e14)
    (priv : (traceWith e sig b r).cpu.CPL = 0)
    (down : ramReadU32 (traceWith e sig b r).cpu.external 0x62a9d8 = 0)
    (prior : c = .cq → (traceWith e sig b r).nic.dev.ctrl.txSqDestroyed = true)
    (data : Bytes c (traceWith e sig b r).cpu.external)
    (write : t.external.ram = NicBar.store (traceWith e sig b r).cpu.external
      Reg.aqDb (BitVec.ofNat 32 (c.index + 1)))
    (targets : let a := steppedWith e sig b r
               DmaRun.ServiceTargets a.nic.cfg a.nic.dev t.external.ram (e.nicInput a.stepNum)) :
    Tx.destroyCommand KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) r c.index ∧
    Bytes c (traceWith e sig b (r+1)).cpu.external := by
  have log := doorbell step armed (by decide : Reg.aqDb ∈ triggers) write
    (by cases c <;> decide)
  refine ⟨⟨priv,ip,down,?_,?_,data.zero⟩,?_⟩
  · rw [log]
    cases c <;> exact .head _
  · cases c with
    | sq => exact .inl ⟨rfl,data.word⟩
    | cq => exact .inr ⟨rfl,data.word,prior rfl⟩
  · refine Bytes.after (t := t) ?_ boot step targets
    rw [write]
    exact data.frame (bar_preserves (by decide) _)

def Unanswered (c : DestroyCommand) (o : TraceEvents) (r k : Nat) : Prop :=
  ∀ i, r ≤ i → i < k → ∀ x ∈ (o i).deviceJournal,
    ¬ Dma.within x (enaAcqBase + 64 * c.index) 64

structure Outstanding (c : DestroyCommand) (s : TraceStates) (o : TraceEvents)
    (r k : Nat) : Prop where
  issued : Tx.destroyCommand KernelLinkMap.pinned s o r c.index
  before : r < k
  bytes : Bytes c (s k).cpu.external
  clear : Unanswered c o r k

omit [Kernel.Proofs.NetworkConfig] in
theorem Outstanding.begin (issued : Tx.destroyCommand KernelLinkMap.pinned s o r c.index)
    (bytes : Bytes c (s (r+1)).cpu.external)
    (clear : ∀ x ∈ (o r).deviceJournal, ¬ Dma.within x (enaAcqBase + 64 * c.index) 64) :
    Outstanding c s o r (r+1) := by
  refine ⟨issued,Nat.lt_succ_self _,bytes,?_⟩
  intro i lo hi
  rw [show i = r by omega]
  exact clear

omit [Kernel.Proofs.NetworkConfig] in
theorem Outstanding.atStep (h : Outstanding c s o r k)
    (dma : (s k).nic.cfg.dma = c6iMetalLayout.nicDma)
    (down : ramReadU32 (s k).cpu.external 0x62a9d8 = 0)
    (pending : Pending c (s k).nic.dev) :
    Tx.owedDestroyAt KernelLinkMap.pinned s o k c :=
  ⟨down,⟨r,h.before,h.issued⟩,pending.head,pending.tail,pending.owed dma h.bytes⟩

end Destroy
end Kernel.Proofs.Direct.NetRun
