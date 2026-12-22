import Kernel.Proofs.NicAdminAcq
import Kernel.Proofs.FlowCertAdminRead
import Kernel.Proofs.ByteFrame
import Kernel.Proofs.FlowCertQueueCommand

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

variable {cfg : Ena.Config} {m : Ram}

structure CqReply (h id : Nat) (r : Ram) : Prop where
  index : Bytes r (slot h + 8) 2 (Service.Shadow.octets id)
  depth : Bytes r (slot h + 10) 2 (Service.Shadow.octets 256)
  clear : Bytes r (slot h + 16) 4 (Service.Shadow.octets 0)

structure SqReply (h db : Nat) (r : Ram) : Prop where
  index : Bytes r (slot h + 8) 2 (Service.Shadow.octets 0)
  offset : Bytes r (slot h + 12) 4 (Service.Shadow.octets db)

variable {h id db off n : Nat} {r r' : Ram}

theorem slotFit (h : Nat) : slot h + 64 ≤ 2^64 := by
  have hi : slot h + 64 ≤ 0x1602800 := (slot_range h).2
  omega

theorem CqReply.frame (x : CqReply h id r) (fr : Frame (Window (slot h + 8) 12) r r') :
    CqReply h id r' := by
  have fit := slotFit h
  exact ⟨x.index.frame fr (by omega) (by intro p hp; unfold Window at hp ⊢; omega),
    x.depth.frame fr (by omega) (by intro p hp; unfold Window at hp ⊢; omega),
    x.clear.frame fr (by omega) (by intro p hp; unfold Window at hp ⊢; omega)⟩

theorem SqReply.frame (x : SqReply h db r) (fr : Frame (Window (slot h + 8) 8) r r') :
    SqReply h db r' := by
  have fit := slotFit h
  exact ⟨x.index.frame fr (by omega) (by intro p hp; unfold Window at hp ⊢; omega),
    x.offset.frame fr (by omega) (by intro p hp; unfold Window at hp ⊢; omega)⟩

theorem acqSlice (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (v : Nat) (hi : off+n ≤ 64) :
    Bytes (putField s (slot h + off) n v).ram (slot h + off) n (Service.Shadow.octets v) := by
  obtain ⟨low,high⟩ := slot_range h
  have fit := slotFit h
  rw [(acq_field dma s v (by omega) (by omega)).2]
  intro i lt
  rw [peek_put _ _ _ _ _ (by omega),addr_nat (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem acqKeep (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma)
    {k len : Nat} (v : Nat) (hi : off+n ≤ 64)
    (apart : off+n ≤ k ∨ k+len ≤ off) :
    Frame (Window (slot h + k) len) s.ram (putField s (slot h + off) n v).ram := by
  obtain ⟨low,high⟩ := slot_range h
  have fit := slotFit h
  rw [(acq_field dma s v (by omega) (by omega)).2]
  intro p hp
  unfold Window at hp
  rw [peek_put _ _ _ _ _ (by omega),ite_eq_right (by omega)]

theorem clearedWord (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma) (h : Nat) :
    Bytes (putField s (slot h+4) 60 0).ram (slot h+16) 4 (Service.Shadow.octets 0) := by
  intro i hi
  have p := acqSlice (h := h) (off := 4) (n := 60) s dma 0 (by decide) (12+i) (by omega)
  rw [show slot h + 4 + (12+i) = slot h + 16 + i by omega] at p
  simpa [Service.Shadow.octets] using p

theorem cqWords (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma) (id : Nat)
    (clear : Bytes s.ram (slot h+16) 4 (Service.Shadow.octets 0)) :
    CqReply h id (cqBody s (slot h) id).ram := by
  let t := putField s (slot h+20) 4 0x71c
  let u := putField t (slot h+8) 2 id
  have fit := slotFit h
  have fr : Frame (Window (slot h+16) 4) s.ram (cqBody s (slot h) id).ram :=
    (acqKeep (h := h) (k := 16) (len := 4) (off := 20) (n := 4) s dma 0x71c (by decide) (by decide)).trans
      ((acqKeep (h := h) (k := 16) (len := 4) (off := 8) (n := 2) t dma id (by decide) (by decide)).trans
        (acqKeep (h := h) (k := 16) (len := 4) (off := 10) (n := 2) u dma 256 (by decide) (by decide)))
  refine ⟨?_,acqSlice u dma _ (by decide),clear.frame fr (by omega) (fun _ hp => hp)⟩
  have before : Bytes u.ram (slot h+8) 2 (Service.Shadow.octets id) :=
    acqSlice t dma _ (by decide)
  exact before.frame (acqKeep (h := h) (k := 8) (len := 2) (off := 10) (n := 2) u dma 256 (by decide) (by decide))
    (by omega) (fun _ hp => hp)

theorem sqWords (s : Kernel.Proofs.Checked.Ena.Step cfg m) (dma : cfg.dma = c6iMetalLayout.nicDma) (h db : Nat) :
    SqReply h db (sqBody s (slot h) db).ram := by
  let t := putField s (slot h+8) 2 0
  have fit := slotFit h
  refine ⟨?_,acqSlice t dma _ (by decide)⟩
  have before : Bytes t.ram (slot h+8) 2 (Service.Shadow.octets 0) :=
    acqSlice s dma _ (by decide)
  exact before.frame (acqKeep (h := h) (k := 8) (len := 2) (off := 12) (n := 4) t dma db (by decide) (by decide))
    (by omega) (fun _ hp => hp)

end Kernel.Proofs.Direct.FlowCert
