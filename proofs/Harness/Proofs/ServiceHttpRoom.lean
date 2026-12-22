import Harness.Proofs.ServiceHttpEntry

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Secure (globalEnd Access)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t : X86.State σ} {key body : Bytes}
    {lo hi n : Nat} {ra x : Word}

def StackArea (s : X86.State σ) (lo hi : Nat) : Prop :=
  ∀ (x : Word) (n : Nat), n = 1 ∨ n = 4 ∨ n = 8 →
    lo ≤ x.toNat → x.toNat + n ≤ hi → DataReadable s x n ∧ DataWritable s x n

theorem StackArea.lower (a : StackArea s lo hi) (floorOk : floor ≤ lo)
    (start : lo + 8*n ≤ x.toNat) (stop : x.toNat ≤ hi) : Lower s x n := by
  induction n generalizing x with
  | zero => rw [Lower]; omega
  | succ n ih =>
    have less : (x-8).toNat = x.toNat - 8 :=
      BitVec.toNat_sub_of_le (by change 8 ≤ x.toNat; omega)
    obtain ⟨read,write⟩ := a (x-8) 8 (by decide) (by omega) (by omega)
    exact ⟨by omega,write,read,ih (by omega) (by omega)⟩

theorem fullInput (h : Saved s 0x1a82 6 [ra]) (high : globalEnd ≤ lo)
    (space : lo + 1768 ≤ (stackPtr s).toNat) (top : (stackPtr s).toNat ≤ hi)
    (a : StackArea s lo hi) (tls : Access s)
    (input : WritableRange s inBuf 16396) (line : WritableRange s lineBuf 8193)
    (ro : ReadOnlyMapped s) (data : KeyAt s key) (wire : BodyAt s (gpr s 6) body)
    (access : gpr s 7 = accessPtr) (output : gpr s 1 = rawPtr)
    (count : (dword s 2).toNat = body.length) : PostInput s ra key body := by
  have small := (stackPtr s).isLt
  have dist : (localBase s).toNat + 1496 = (stackPtr s).toNat := by
    rw [localBase,BitVec.toNat_sub_of_le (by change 1496 ≤ (stackPtr s).toNat; omega)]
    change (stackPtr s).toNat - 1496 + 1496 = _
    omega
  let d := localBase s + 1416
  have addr : d.toNat = (localBase s).toNat + 1416 := by
    unfold d
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (1416 : Word).toNat = 1416 by rfl] <;> omega
  have d8 : (d+8).toNat = d.toNat + 8 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (8 : Word).toNat = 8 by rfl] <;> omega
  have d16 : (d+16).toNat = d.toNat + 16 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (16 : Word).toNat = 16 by rfl] <;> omega
  have d24 : (d+24).toNat = d.toNat + 24 := by
    rw [BitVec.toNat_add_of_lt] <;> simp only [show (24 : Word).toNat = 24 by rfl] <;> omega
  obtain ⟨r0,w0⟩ := a d 8 (by decide) (by omega) (by omega)
  obtain ⟨r8,w8⟩ := a (d+8) 8 (by decide) (by omega) (by omega)
  obtain ⟨r16,w16⟩ := a (d+16) 8 (by decide) (by omega) (by omega)
  obtain ⟨r24,w24⟩ := a (d+24) 4 (by decide) (by omega) (by omega)
  have bytes : ∀ i, i < 1408 → DataReadable s (bump (localBase s) i) 1 ∧
      DataWritable s (bump (localBase s) i) 1 := by
    intro i lt
    have pos : (bump (localBase s) i).toNat = (localBase s).toNat + i := by
      rw [bump,BitVec.toNat_add_of_lt] <;> simp only [BitVec.toNat_ofNat] <;> omega
    exact a _ _ (by decide) (by omega) (by omega)
  have low := Nat.le_trans (by decide : floor ≤ globalEnd) high
  have rwBuf : WritableRange s (localBase s) 1408 :=
    ⟨Nat.le_trans (by decide : endText ≤ floor) (by omega),by omega,fun i lt => (bytes i lt).2⟩
  have room : RequestSpace s (localBase s) d :=
    ⟨addr.symm,by omega,r0,r8,r16,r24,w8,rwBuf,fun i lt => (bytes i lt).1⟩
  have slots : SlotsWritable s d :=
    ⟨Nat.le_trans (by decide : Launch.Machine.textEnd ≤ floor) (by omega),
      by omega,w0,w8,w16,w24⟩
  exact ⟨h,by omega,tls,a.lower low (by omega) (by omega),room,slots,
    fun x left right => a x 1 (by decide) (by omega) (by omega),input,line,ro,data,wire,
    access,output,count⟩

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
