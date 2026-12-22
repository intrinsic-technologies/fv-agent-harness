import Kernel.Proofs.FlowCertAdminRead
import Kernel.Proofs.ServiceTailStage
import Kernel.Proofs.Loop
import Kernel.Proofs.NicBarEventRing

namespace Kernel.Proofs.Direct.FlowCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

open Kernel.Proofs.Checked.Ena NicAdmin
open scoped Service
openEnaInternals

def noticeOutside (h : Nat) (p : Addr) :=
  ¬ Window (slot h) 64 p ∧ ¬ Window 0xa8000030 4 p

structure Notice {cfg : Ena.Config} {m : Ram} (h : Nat) (s t : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  frame : Frame (noticeOutside h) s.ram t.ram
  log : Dma.aenqWrites t.journal = Dma.aenqWrites s.journal
  tx : t.txFrames = s.txFrames
  produced : t.nic.ctrl.produced = s.nic.ctrl.produced
  link : t.nic.ctrl.link = s.nic.ctrl.link
  credits : t.nic.ctrl.credits = s.nic.ctrl.credits
  pending : t.nic.ctrl.pendingEvents = s.nic.ctrl.pendingEvents

variable {cfg : Ena.Config} {m : Ram} {s t u : Kernel.Proofs.Checked.Ena.Step cfg m} {h a n : Nat}

theorem Notice.refl (h : Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Notice h s s :=
  ⟨.refl _,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem Notice.trans (x : Notice h s t) (y : Notice h t u) : Notice h s u :=
  ⟨x.frame.trans y.frame,y.log.trans x.log,y.tx.trans x.tx,y.produced.trans x.produced,
    y.link.trans x.link,y.credits.trans x.credits,y.pending.trans x.pending⟩

theorem Notice.acq (x : Notice h s t) :
    Frame (fun p => Window enaAcqBase 2048 p ∧ ¬ Window (slot h) 64 p) s.ram t.ram := by
  apply x.frame.mono
  rintro p ⟨hp,out⟩
  refine ⟨out,?_⟩
  unfold Window enaAcqBase enaDmaBase at hp
  unfold Window
  omega

theorem Notice.slotFrame {k : Nat} (x : Notice h s t) (ne : k % 32 ≠ h % 32) :
    Frame (Window (slot k) 64) s.ram t.ram := by
  apply x.acq.mono
  intro p hp
  obtain ⟨lo,hi⟩ := slot_range k
  unfold Window at hp ⊢
  refine ⟨by omega,?_⟩
  unfold slot ringEntry at hp ⊢
  omega

theorem Notice.events (x : Notice h s t) : Frame NicBar.EventPage s.ram t.ram := by
  apply x.frame.mono
  intro p hp
  obtain ⟨_,hi⟩ := slot_range h
  change slot h + 64 ≤ 0x1602800 at hi
  unfold NicBar.EventPage Window at hp
  unfold noticeOutside Window
  omega

theorem Notice.bar (x : Notice h s t) : Frame (Service.Shadow.Rest cfg) s.ram t.ram := by
  apply x.frame.mono
  rintro p ⟨hp,out⟩
  have lo := Nat.le_trans cfg.inPciHole.1 hp.1
  change 0xa8000000 ≤ p.toNat at lo
  rw [Service.Shadow.in_tail,Service.bar_base] at out
  obtain ⟨_,hi⟩ := slot_range h
  change slot h + 64 ≤ 0x1602800 at hi
  exact ⟨by unfold Window; omega,out⟩

theorem Notice.ring {k : Nat} {up : Bool} (x : Notice h s t) (ring : NicBar.EventRing s.nic s.ram k up) :
    NicBar.EventRing t.nic t.ram k up := by
  refine ring.carry x.produced x.link ?_ ?_ ?_ x.events
  · rw [x.credits,x.pending]; exact ring.reserved
  · rw [x.credits]; exact ring.room
  · rw [x.pending]; exact ring.pending

theorem Notice.byte (x : Notice h s t) (a : Nat) (v : UInt8) (away : ¬ noticeOutside h (bump a)) :
    Notice h s (putByte t a v) := by
  dsimp only [putByte]
  split
  · refine x.trans ⟨?_,?_,rfl,rfl,rfl,rfl,rfl⟩
    · intro p hp
      change peek (PhysicalMemory.write t.ram (bump a) v) p = _
      have ne : bump a ≠ p := fun eq => away (eq.symm ▸ hp)
      rw [peek_write,ite_eq_right ne]
    · simp [Dma.aenqWrites,Kernel.Proofs.Checked.Ena.Step.journal,List.filter_append]
  · exact x

theorem Notice.write (x : Notice h s t) (v : Nat → UInt8)
    (away : ∀ i < n, ¬ noticeOutside h (bump (a+i))) :
    Notice h s ((List.range n).foldl (fun r j => putByte r (a+j) (v j)) t) := by
  induction n with
  | zero => exact x
  | succ k ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (ih (fun i hi => away i (by omega))).byte _ _ (away k (by omega))

theorem Notice.field (x : Notice h s t) (v : Nat) (lo : slot h ≤ a) (hi : a+n ≤ slot h + 64) :
    Notice h s (putField t a n v) := by
  refine x.write (Service.Shadow.octets v) ?_
  intro i lt out
  have bound : slot h + 64 ≤ 0x1602800 := (slot_range h).2
  apply out.1
  unfold Window bump
  rw [addr_nat (by omega)]
  omega

theorem Notice.bytes (x : Notice h s t) (v : ByteArray) (lo : slot h ≤ a)
    (hi : a+v.size ≤ slot h+64) : Notice h s (putBytes t a v) := by
  refine x.write (fun i => v[i]!) ?_
  intro i lt out
  have bound : slot h + 64 ≤ 0x1602800 := (slot_range h).2
  apply out.1
  unfold Window bump
  rw [addr_nat (by omega)]
  omega

theorem Notice.tail (x : Notice h s t) (v : Nat) : Notice h s (setReg t Reg.acqTail v) := by
  refine x.write (Service.Shadow.octets v) ?_
  intro i lt out
  apply out.2
  change Window 0xa8000030 4 (bump (cfg.mmioBase.toNat + Reg.acqTail + i))
  rw [Service.bar_base]
  change Window 0xa8000030 4 (bump (0xa8000030+i))
  unfold Window bump
  rw [addr_nat (by omega)]
  omega

end Kernel.Proofs.Direct.FlowCert
