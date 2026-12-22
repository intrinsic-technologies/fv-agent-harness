import Kernel.Proofs.DmaRunHeaderReply
import Kernel.Proofs.DmaRunAdminView
import Kernel.Proofs.NetRunDestroy

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open NicAdmin (slot)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h id code : Nat} {i : Ena.Input} {d z : Ena.Device} {c : DestroyCommand}

abbrev AcqArea := Window enaAcqBase 2048

theorem acq_inside (h j len : Nat) (bound : j+len ≤ 64) :
    Inside AcqArea (bump (slot h) + bump j) len := by
  obtain ⟨lo,hi⟩ := NicAdmin.slot_range h
  rw [bump_add]
  unfold Inside AcqArea Window bump
  change 0x1602000 ≤ slot h at lo
  change slot h+64 ≤ 0x1602800 at hi
  change (BitVec.ofNat 64 (slot h + j)).toNat + len ≤ 2^30 ∧
    0x100000 ≤ (BitVec.ofNat 64 (slot h + j)).toNat ∧
    ∀ p : Addr, (BitVec.ofNat 64 (slot h + j)).toNat ≤ p.toNat →
      p.toNat < (BitVec.ofNat 64 (slot h + j)).toNat + len →
      0x1602000 ≤ p.toNat ∧ p.toNat < 0x1602800
  rw [addr_nat (by omega)]
  exact ⟨by omega,by omega,fun _ _ _ => by omega⟩

theorem AcqHeader.frame (hdr : AcqHeader m h i id code) (fr : Frame AcqArea m n) :
    AcqHeader n h i id code := by
  have start : Inside AcqArea (bump (slot h)) 2 := by
    simpa only [bump_add,Nat.add_zero] using acq_inside h 0 2 (by decide)
  exact ⟨(fr.load start).trans hdr.ident,
    (fr.load (acq_inside h 2 1 (by decide))).trans hdr.status,
    (fr.load (acq_inside h 3 1 (by decide))).trans hdr.flags,
    (fr.load (acq_inside h 4 2 (by decide))).trans hdr.extended,
    (fr.load (acq_inside h 6 2 (by decide))).trans hdr.head⟩

def Marker (h : Nat) (m : Ram) := memLoad m (bump (slot h)+3) 8 = 0

theorem Marker.frame (h0 : Marker h m) (fr : Frame AcqArea m n) : Marker h n :=
  (fr.load (n := 8) (acq_inside h 3 1 (by decide))).trans h0

def Answer (h : Nat) (d : Ena.Device) (m : Ram) : Prop :=
  ∃ i, ReplyHeader h h i false none d m

def Poll (h : Nat) (d : Ena.Device) (m : Ram) : Prop :=
  (d.adminHead = h ∧ d.ctrl.failed = false ∧ Marker h m) ∨ Answer h d m

def ReadId (h : Nat) (m : Ram) : Prop :=
  ∀ cmd, readBytes m (ringEntry enaAqBase 32 64 h) 64 = some cmd → field cmd 0 2 = h

theorem read_destroy (wire : NetRun.Destroy.Bytes c m) : ReadId c.index m := by
  intro cmd rd
  have ent : ringEntry enaAqBase 32 64 c.index = NetRun.Destroy.entry c := by
    cases c <;> rfl
  rw [ent,wire.read] at rd
  cases Option.some.inj rd
  cases c <;> decide +kernel

theorem Answer.frame (done : Answer h d m) (same : adminView z = adminView d)
    (fr : Frame AcqArea m n) : Answer h z n := by
  obtain ⟨u,hdr⟩ := done
  obtain ⟨v,fit,data,sticky⟩ := hdr.result
  exact ⟨u,(congrArg Ena.Device.adminHead same).trans hdr.head,
    (congrArg (fun x => x.ctrl.adminTail) same).trans hdr.tail,
    v,fit,data.frame fr,(congrArg (fun x => x.ctrl.failed) same).trans sticky⟩

theorem Poll.frame (p : Poll h d m) (same : adminView z = adminView d)
    (fr : Frame AcqArea m n) : Poll h z n := by
  rcases p with ⟨head,ok,clear⟩ | done
  · exact .inl ⟨(congrArg Ena.Device.adminHead same).trans head,
      (congrArg (fun x => x.ctrl.failed) same).trans ok,clear.frame fr⟩
  · exact .inr (done.frame same fr)

theorem Poll.hit (p : Poll h d m) (hit : memLoad m (bump (slot h)+3) 8 ≠ 0) :
    Answer h d m := p.resolve_left fun r => hit r.2.2

theorem Poll.notify (p : Poll h s.nic s.ram) (dma : cfg.dma = c6iMetalLayout.nicDma)
    (small : h < 13) (req : ReadId h s.ram) (i : Ena.Input)
    {tail : Nat} (live : s.nic.ctrl.adminTail = some tail)
    (regs : NicBar.AdminRegs cfg s.ram) (next : tail = s.nic.adminHead+1) :
    let t := adminNotify i (withCtrl s {s.nic.ctrl with adminTail := none}) tail
    Poll h t.nic t.ram := by
  rcases p with ⟨head,ok,clear⟩ | ⟨_,hdr⟩
  · let a := withCtrl s {s.nic.ctrl with adminTail := none}
    have idx : a.nic.adminHead = h := head
    have good : a.nic.ctrl.failed = false := ok
    have empty : a.nic.ctrl.adminTail = none := rfl
    change Poll h (adminNotify i a tail).nic (adminNotify i a tail).ram
    rcases notify_header dma i a tail (by rw [idx]; exact small) regs next with same | ⟨cmd,rd,out⟩
    · rw [same]
      exact .inl ⟨idx,good,clear⟩
    · rw [idx] at rd
      rw [idx,good,empty,req cmd rd] at out
      exact .inr ⟨i,out⟩
  · rw [hdr.tail] at live
    contradiction

end Kernel.Proofs.Direct.DmaRun
