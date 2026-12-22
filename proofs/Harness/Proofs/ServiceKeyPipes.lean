import Harness.Proofs.ServiceKeyRegions
import Harness.Proofs.ServiceMainFailure

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd dstEnd srcAddr dstAddr)
variable [DataModel σ] {root : X86.State σ} {p : Port} {key : Option Bytes}
  {a b : X86.State σ} {bs : Bytes} {env : Secure.Environment σ} {ra : Word}

theorem Base.offset (h : Base root s) {n : Nat} (le : n ≤ 80) :
    gpr s 5 + -BitVec.ofNat 64 n = bump (stackPtr s) (80-n) := by
  have num : BitVec.ofNat 64 80 = BitVec.ofNat 64 n + BitVec.ofNat 64 (80-n) := by
    rw [←BitVec.ofNat_add,Nat.add_sub_of_le le]
  rw [h.bp,locals,bump,BitVec.add_assoc]
  congr 1
  change -BitVec.ofNat 64 n = -BitVec.ofNat 64 80 + _
  rw [num,BitVec.neg_add,BitVec.sub_add_cancel]

theorem Base.header (h : Base root s) :
    (gpr s 5 + (-46#64)).toNat = (stackPtr s).toNat + 34 := by
  have size : (stackPtr s).toNat + 40 < 2^64 := by rw [h.dist]; exact BitVec.isLt _
  rw [h.offset (n := 46) (by decide),bump,BitVec.toNat_add_of_lt]
  · rfl
  · change (stackPtr s).toNat + 34 < 2^64; omega

def Port.Safe (p : Port) (s : X86.State σ) := apart (p.base s) (p.limit s).toNat

theorem Base.readSafe (h : Base root s) : Port.requestHead.Safe s := by
  have bound : (stackPtr s).toNat + 40 < 2^64 := by rw [h.dist]; exact BitVec.isLt _
  have high := h.high
  have order : dstEnd ≤ srcEnd := by decide
  change apart (gpr s 5 + (-46#64)) 5
  unfold apart
  rw [h.header]
  exact ⟨by omega,.inr (by omega),.inr (by omega)⟩

theorem Base.writeSafe (h : Base root s) : Port.replyHead.Safe s := h.readSafe

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem querySafe (ptr : gpr s 15 = 0x100de7db0) (len : (dword s 12).toNat ≤ 0x200000) :
    Port.requestData.Safe s := by
  change apart (gpr s 15) (dword s 12).toNat
  rw [ptr]
  exact ⟨Nat.le_trans (Nat.add_le_add_left len _) (by decide),.inr (by decide),
    .inl (Nat.le_trans (Nat.add_le_add_left len _) (by decide))⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem batchSafe (ptr : gpr s 8 = 0x1003666b0) (len : (dword s 9).toNat ≤ 0x100000) :
    Port.replyData.Safe s := by
  change apart (gpr s 8) (dword s 9).toNat
  rw [ptr]
  exact ⟨Nat.le_trans (Nat.add_le_add_left len _) (by decide),
    .inl (Nat.le_trans (Nat.add_le_add_left len _) (by decide)),
    .inl (Nat.le_trans (Nat.add_le_add_left len _) (by decide))⟩

theorem failureSafe (p : Failure.Stack root s ra)
    (high : srcEnd + 8 ≤ (pushAddr root).toNat) : Port.failure.Safe s := by
  change apart (gpr s 5 + (-8#64)) 5
  unfold apart
  rw [p.bp,←BitVec.sub_eq_add_neg,BitVec.toNat_sub_of_le]
  · have order : dstEnd ≤ srcEnd := by decide
    have := (pushAddr root).isLt
    rw [show (8#64).toNat = 8 by rfl]
    exact ⟨by omega,.inr (by omega),.inr (by omega)⟩
  · change 8 ≤ (pushAddr root).toNat; omega

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Port.Args.safe (arg : Args p s a) (h : p.Safe s)
    (lt : p.used s < (p.limit s).toNat) :
    apart (gpr a 6) (gpr a 2).toNat := by
  rw [arg.address,arg.count,BitVec.toNat_ofNat]
  exact apart.slice h lt (Nat.le_trans (Nat.mod_le _ _) (Nat.min_le_left _ _))

theorem Port.Result.safe (r : Result env p s a b t bs) (h : p.Safe s) : p.Safe t := by
  rw [Safe,r.base,r.limit]; exact h

end JobChannel.HTTPS.Agent.ServiceElf.Code
