import Kernel.Proofs.DmaRunHeader

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout Kernel.Spec.Platform
open Service.Shadow (octets)
open NicAdmin (slot)
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {h : Nat} {failed : Bool} {tail : Option Nat}

structure Payload (h : Nat) (failed : Bool) (tail : Option Nat) (s : Kernel.Proofs.Checked.Ena.Step cfg m) : Prop where
  clean : s.nic.ctrl.failed = failed
  pending : s.nic.ctrl.adminTail = tail
  zero : memLoad s.ram (bump (slot h + 4)) 16 = 0

theorem clear_payload (dma : cfg.dma = c6iMetalLayout.nicDma) (s : Kernel.Proofs.Checked.Ena.Step cfg m) (h : Nat) :
    Payload h s.nic.ctrl.failed s.nic.ctrl.adminTail (putField s (slot h+4) 60 0) := by
  obtain ⟨lo,hi⟩ := NicAdmin.slot_range h
  obtain ⟨nic,ram⟩ := NicAdmin.acq_field dma s (a := slot h+4) (n := 60) 0 (by omega) (by omega)
  refine ⟨congrArg (fun d => d.ctrl.failed) nic,congrArg (fun d => d.ctrl.adminTail) nic,?_⟩
  change slot h + 64 ≤ 0x1602800 at hi
  rw [ram]
  apply BusMemory.ValueAt.ram _ rfl
  intro i hi'
  unfold bump
  rw [peek_put _ _ _ _ _ (by omega),← BitVec.ofNat_add,addr_nat (by omega),
    ite_eq_left (by omega),Nat.add_sub_cancel_left]
  rfl

private theorem Payload.byte (p : Payload h failed tail s) {a : Nat} (v : UInt8)
    (lo : slot h + 8 ≤ a) (hi : a < 2^64) : Payload h failed tail (putByte s a v) := by
  dsimp only [putByte]
  split
  · refine ⟨p.clean,p.pending,Eq.trans ?_ p.zero⟩
    apply memLoad_congr
    intro i hi'
    have ne : BitVec.ofNat 64 a ≠ bump (slot h + 4) + BitVec.ofNat 64 i := by
      unfold bump
      rw [← BitVec.ofNat_add,Ne,addr_eq,addr_nat hi,addr_nat (by omega)]
      omega
    change (peek (PhysicalMemory.write s.ram (BitVec.ofNat 64 a) v) _).getD 0 = (peek _ _).getD 0
    rw [peek_write,ite_eq_right ne]
  · exact p

private theorem Payload.store (p : Payload h failed tail s) {a n : Nat} (f : Nat → UInt8)
    (lo : slot h + 8 ≤ a) (hi : a+n ≤ slot h+64) :
    Payload h failed tail ((List.range n).foldl (fun t j => putByte t (a+j) (f j)) s) := by
  have top : slot h + 64 ≤ 0x1602800 := (NicAdmin.slot_range h).2
  apply List.foldlRecOn (motive := Payload h failed tail) _ _ p
  intro t ht j hj
  have := List.mem_range.mp hj
  exact ht.byte _ (by omega) (by omega)

private theorem Payload.scalar (p : Payload h failed tail s) {a n : Nat} (v : Nat)
    (lo : slot h + 8 ≤ a) (hi : a+n ≤ slot h+64) :
    Payload h failed tail (putField s a n v) :=
  p.store (octets v) lo hi

private theorem Payload.mac (p : Payload h failed tail s) :
    Payload h failed tail (putBytes s (slot h+32) cfg.mac.toBytes) := by
  have size : cfg.mac.toBytes.size = 6 := rfl
  exact p.store (a := slot h+32) (n := cfg.mac.toBytes.size) (fun j => cfg.mac.toBytes[j]!) (by omega) (by omega)

private theorem Payload.queue (p : Payload h failed tail s) (tx : Bool) (q : IoQueue) :
    Payload h failed tail (withQueue s tx q) := by
  cases tx <;> exact ⟨p.clean,p.pending,p.zero⟩

private theorem Payload.words (p : Payload h failed tail s) (ws : List Nat)
    (short : ws.length ≤ 14) : Payload h failed tail (putWords s (slot h+8) ws) := by
  apply List.foldlRecOn (motive := Payload h failed tail) _ _ p
  rintro y prev ⟨v,j⟩ mem
  have bound : j < ws.length + 0 := List.snd_lt_of_mem_zipIdx mem
  exact prev.scalar v (by omega) (by omega)

def PreparedReply (h : Nat) (failed : Bool) (tail : Option Nat) (v : Kernel.Proofs.Checked.Ena.Step cfg m × Nat) : Prop :=
  Payload h failed tail v.1 ∧ v.2 < 256

private theorem PreparedReply.done {code : Nat} (p : Payload h failed tail s) (hc : code < 256) :
    PreparedReply h failed tail (s,code) := ⟨p,hc⟩

private theorem Payload.cq (p : Payload h failed tail s) (cmd : ByteArray) :
    PreparedReply h failed tail (createCq s cmd (slot h)) := by
  simp only [createCq,Id.run,pure,bind]
  repeat' first
    | with_reducible apply PreparedReply.done
    | with_reducible apply Payload.scalar
    | with_reducible apply Payload.queue
    | exact ⟨p.clean,p.pending,p.zero⟩
    | decide
    | split
    | omega

private theorem Payload.sq (p : Payload h failed tail s) (cmd : ByteArray) :
    PreparedReply h failed tail (createSq s cmd (slot h)) := by
  simp only [createSq,Id.run,pure]
  repeat' first
    | with_reducible apply PreparedReply.done
    | with_reducible apply Payload.scalar
    | with_reducible apply Payload.queue
    | exact ⟨p.clean,p.pending,p.zero⟩
    | decide
    | split
    | omega

private theorem Payload.destroySqResult (p : Payload h failed tail s) (cmd : ByteArray) :
    PreparedReply h failed tail (destroySq s cmd) := by
  simp only [destroySq,Id.run,pure]
  repeat' first
    | with_reducible apply PreparedReply.done
    | with_reducible apply Payload.queue
    | exact ⟨p.clean,p.pending,p.zero⟩
    | decide
    | split

private theorem Payload.destroyCqResult (p : Payload h failed tail s) (cmd : ByteArray) :
    PreparedReply h failed tail (destroyCq s cmd) := by
  simp only [destroyCq,Id.run,pure]
  repeat' first
    | with_reducible apply PreparedReply.done
    | with_reducible apply Payload.queue
    | exact ⟨p.clean,p.pending,p.zero⟩
    | decide
    | split

private theorem PreparedReply.choose {b : Prop} [Decidable b] {x y : Kernel.Proofs.Checked.Ena.Step cfg m × Nat}
    (p : PreparedReply h failed tail x) (q : PreparedReply h failed tail y) :
    PreparedReply h failed tail (if b then x else y) := by split <;> assumption

set_option maxHeartbeats 1200000 in
theorem Payload.command (p : Payload h failed tail s) (cmd : ByteArray) :
    PreparedReply h failed tail (adminCommand s cmd (slot h)) := by
  simp only [adminCommand]
  split
  · exact p.sq cmd
  · exact p.destroySqResult cmd
  · exact p.cq cmd
  · exact p.destroyCqResult cmd
  all_goals
    repeat' first
      | with_reducible apply PreparedReply.choose
      | with_reducible apply PreparedReply.done
      | with_reducible exact p
      | with_reducible apply Payload.scalar
      | with_reducible apply Payload.mac
      | with_reducible apply Payload.words
      | split
      | exact ⟨p.clean,p.pending,p.zero⟩
      | decide
      | simp only [List.length_cons,List.length_nil]
      | omega

end Kernel.Proofs.Direct.DmaRun
