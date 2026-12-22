import Harness.Proofs.ProcessTransportPollSave

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t root : X86.State σ}
    {i j n : Nat} {vs : List Word}

def saves (root : X86.State σ) (vs : List Word) : List Word :=
  gpr root 3 :: gpr root 12 :: gpr root 13 :: gpr root 14 :: gpr root 15 :: gpr root 5 :: vs

structure Here (root s : X86.State σ) (i n : Nat) (vs : List Word) : Prop where
  frame : ∃ x y z, Fr s i n (x :: y :: z :: saves root vs)
  depth : (stackPtr s).toNat + 72 = (stackPtr root).toNat
  bp : gpr s 5 = stackPtr root - 8
  wideSlot : DataWritable s (stackPtr s + 8) 8
  pairSlot : DataWritable s (stackPtr s + 8 + 8) 8

theorem Here.readOnly (h : Here root s i n vs) (path : CertPath s t j)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) :
    Here root t j n vs := by
  obtain ⟨x,y,z,p⟩ := h.frame
  exact ⟨⟨x,y,z,path.mapped,path.wide,path.ready,path.ip,p.bank.same sp path.mem⟩,
    by rw [sp]; exact h.depth,bp.trans h.bp,
    by rw [sp]; exact h.wideSlot.of_external_eq path.mem,
    by rw [sp]; exact h.pairSlot.of_external_eq path.mem⟩

theorem start [StackModel σ] [Separate σ] (p : Fr s 0x75d (n+9) vs) :
    ∃ t, CertWalk s t ∧ Here s t 0x76e n vs ∧
      Binary.Change s t ((stackPtr s).toNat-48) (stackPtr s).toNat := by
  obtain ⟨a,path,h⟩ := pollSaves (n := n+3) p
  obtain ⟨t,pt,gt⟩ := (CertPath.start h.here).edit (op := op76a p.wide) 0x76e 4
    (gpr a 4 - 24) (pinned76a p.wide) h.here.ip rfl rfl
  have sp : stackPtr t = stackPtr a - 24 := by change gpr t 4 = _; rw [gt]; rfl
  have sub : stackPtr t = stackPtr a - 8 - 8 - 8 := by
    rw [sp,BitVec.sub_sub,BitVec.sub_sub]; rfl
  have room := h.frame.bank.free
  have ch : Binary.Change a t 0 0 := .still pt.mem
  have high : floor+8 ≤ (stackPtr a).toNat := room.1
  have depth := h.sp
  refine ⟨t,path.join pt.walk,⟨⟨memLoad t.external (stackPtr t) 64,
    memLoad t.external (stackPtr t + 8) 64,memLoad t.external (stackPtr t + 8 + 8) 64,
    pt.mapped,p.wide,pt.ready,pt.ip,?_,?_,rfl,?_,rfl,?_,rfl,?_⟩,?_,?_,?_,?_⟩,
    (h.delta.expand (by omega) (Nat.le_refl _)).then (.still pt.mem)⟩
  · rw [sub]; exact room.2.2.2.2.2.2.2.2.2.move ch
  · rw [sub]; exact ch.read room.2.2.2.2.2.2.2.2.1
  · rw [sub,BitVec.sub_add_cancel]; exact ch.read room.2.2.2.2.2.1
  · rw [sub,BitVec.sub_add_cancel,BitVec.sub_add_cancel]; exact ch.read room.2.2.1
  · rw [sub,BitVec.sub_add_cancel,BitVec.sub_add_cancel,BitVec.sub_add_cancel]
    exact h.frame.bank.used.move ch (Nat.zero_le _)
  · unfold floor at high
    rw [sp,BitVec.toNat_sub_of_le (by change 24 ≤ (stackPtr a).toNat; omega)]
    change (stackPtr a).toNat - 24 + 72 = _
    omega
  · rw [gt]; exact h.bp
  · rw [sub,BitVec.sub_add_cancel]; exact ch.write room.2.2.2.2.1
  · rw [sub,BitVec.sub_add_cancel,BitVec.sub_add_cancel]; exact ch.write room.2.1

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Poll
