import Kernel.Proofs.DmaRunAdmin
import Kernel.Proofs.DmaRunDoorPending
import Kernel.Proofs.RunServiceControl

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution Kernel.Proofs.Checked.Ena
open scoped Service
open RunService (Stores)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device} {n : Nat}

def Door (e : MmioWriteEvent) : Prop :=
  e.offset = Reg.txSqDb ∨ e.offset = Reg.rxSqDb ∨ e.offset = Reg.aqDb

def Early (w : DmaWrite) : Prop :=
  ∀ id p flag, w.cause ≠ .txCq id p flag

def Above (w : DmaWrite) : Prop := 0x1603000 ≤ w.addr.toNat

structure Posted (n : Nat) (d : Ena.Device) : Prop where
  count : d.ctrl.txCompleted = n
  head : 11 ≤ d.adminHead
  read : d.ctrl.readRequest = none
  groups : d.ctrl.groups = 0

def Initial (n : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop :=
  Stores (Posted n) (fun w => Early w ∧ Above w) s

private theorem Initial.update (h : Initial n s) (v : ControllerState)
    (count : v.txCompleted = s.nic.ctrl.txCompleted)
    (read : v.readRequest = s.nic.ctrl.readRequest) (groups : v.groups = s.nic.ctrl.groups) :
    Initial n (withCtrl s v) :=
  ⟨⟨count.trans h.dev.count,h.dev.head,read.trans h.dev.read,groups.trans h.dev.groups⟩,h.log⟩

private theorem Initial.post (h : Initial n s) (tail : Nat) :
    Initial n (ioNotify s false tail) := by
  simp only [ioNotify,Id.run,pure,Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible exact h
    | split
  exact ⟨⟨h.dev.count,h.dev.head,h.dev.read,h.dev.groups⟩,h.log⟩

theorem bar_above (cfg : Ena.Config) {off j : Nat} (hi : off + 4 ≤ barSize) (hj : j < 4)
    (v : UInt8) :
    Above ⟨.other,BitVec.ofNat 64 (cfg.mmioBase.toNat + off + j),v⟩ := by
  have b := Service.bar_bound cfg
  have lo : 0xa8000000 ≤ cfg.mmioBase.toNat := cfg.inPciHole.1
  change 0x1603000 ≤ (BitVec.ofNat 64 (cfg.mmioBase.toNat + off + j)).toNat
  rw [addr_nat (by omega)]
  omega

theorem Initial.door (h : Initial n s) (e : MmioWriteEvent) (ok : Door e) :
    Initial n (handle s e) := by
  have bound : e.offset + 4 ≤ barSize := by
    rcases ok with h|h|h <;> rw [h] <;> decide
  have armed : Initial n (setReg s e.offset sentinel.toNat) :=
    Stores.scalar h _ _ _ _ fun j hj b =>
      ⟨fun _ _ _ eq => by contradiction,bar_above cfg bound hj b⟩
  have reset : (e.offset == Reg.devCtl) = false := by
    rcases ok with h|h|h <;> rw [h] <;> decide
  have read : (e.offset == Reg.mmioRead) = false := by
    rcases ok with h|h|h <;> rw [h] <;> decide
  simp only [handle,reset,read,Bool.false_eq_true,ite_false]
  repeat' first
    | with_reducible exact armed
    | with_reducible exact armed.post _
    | with_reducible exact armed.update _ rfl rfl rfl
    | split

theorem initial (d : Ena.Device) (read : d.ctrl.readRequest = none)
    (groups : d.ctrl.groups = 0) (head : 11 ≤ d.adminHead)
    (events : ∀ e ∈ barEvents cfg m, Door e) :
    Initial d.ctrl.txCompleted ((barEvents cfg m).foldl handle (beginStep cfg d m)) := by
  apply List.foldlRecOn (motive := Initial d.ctrl.txCompleted) _ _
    ⟨⟨rfl,head,read,groups⟩,fun _ h => by contradiction⟩
  exact fun _ h e he => h.door e (events e he)

structure Cleared (n : Nat) (d : Ena.Device) : Prop where
  count : d.ctrl.txCompleted = n
  empty : d.ctrl.adminTail = none
  groups : d.ctrl.groups = 0

def Accepted (n : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop := Stores (Cleared n) Early s

theorem Accepted.notify (h : Accepted n s) (i : Ena.Input) (tail : Nat)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (pending : TeardownAt s tail) :
    Accepted n (adminNotify i s tail) := by
  rcases teardown s i tail dma pending with idle | reply
  · rw [idle]
    exact h
  refine ⟨⟨reply.dev.held.count.trans h.dev.count,reply.dev.tail.trans h.dev.empty,
    reply.dev.event.groups.trans h.dev.groups⟩,?_⟩
  obtain ⟨ws,log,_,kind⟩ := reply.log
  intro w hit
  have hw : w ∈ (adminNotify i s tail).journal := List.mem_reverse.mpr hit
  rw [log] at hw
  rcases List.mem_append.mp hw with prev | store
  · exact h.log w (List.mem_reverse.mp prev)
  · intro id p flag
    rw [kind w store]
    intro bad; cases bad

end Kernel.Proofs.Direct.DmaRun
