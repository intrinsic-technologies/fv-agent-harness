import Harness.Proofs.ServiceElfBufferStr
import Harness.Spec.Service.Http

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Decimal
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open Launch.Machine (pushFrameStep textEnd)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u root : X86.State σ} {i j n : Nat} {ra v d base used cap src : Word} {xs : Bytes} {vs : List Word}

def num (n : Nat) := BitVec.ofNat 64 n
def ten (q : Word) : Word :=
  let r := (leaSpec 32 (q + (q <<< 0) + 0)).setWidth 64
  (leaSpec 32 (r + (r <<< 2) + 0)).setWidth 64
def byte (n : Nat) := (48 + n%10).toUInt8
def amount (n : Nat) := num (n * 2^32)

section
omit [Bindings]

theorem quotient (x : Word) :
    (mulResult x (0xcccccccccccccccd : Word)).2 >>> 3 = num (x.toNat/10) := by
  apply BitVec.eq_of_toNat_eq
  unfold mulResult num
  dsimp only
  rw [BitVec.toNat_ushiftRight,BitVec.extractLsb'_toNat,BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    show (0xcccccccccccccccd : Word).toNat = 0xcccccccccccccccd from rfl,
    BitVec.toNat_ofNat]
  have small : x.toNat * 0xcccccccccccccccd < 2^(64+64) := by omega
  have high : x.toNat * 0xcccccccccccccccd / 2^64 < 2^64 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt high,Nat.div_div_eq_div_mul,
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem digit (n : Nat) :
    (((num n).setWidth 32 - (ten (num (n/10))).setWidth 32).setWidth 8 ||| 48) =
      (byte n).toBitVec := by
  have rem : ((num n).setWidth 32 - (ten (num (n/10))).setWidth 32).setWidth 8 =
      BitVec.ofNat 8 (n%10) := by
    apply BitVec.eq_of_toNat_eq
    simp only [num,ten,leaSpec,BitVec.shiftLeft_zero,BitVec.toNat_setWidth,
      BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_add,BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq,show (0 : Word).toNat = 0 by rfl]
    omega
  have combine : ∀ i : Fin 10, (BitVec.ofNat 8 i.val ||| 48) =
      (48+i.val).toUInt8.toBitVec := by decide
  rw [rem]
  exact combine ⟨n%10,by omega⟩

theorem amount_inc (n : Nat) : amount n + 0x100000000 = amount (n+1) := by
  rw [amount,amount,Nat.succ_mul,num,num,BitVec.ofNat_add]; rfl

theorem shifted (n : Nat) (limit : n ≤ 7) : (amount n).sshiftRight 32 = num n :=
  (show ∀ i : Fin 8, (amount i.val).sshiftRight 32 = num i.val by decide) ⟨n,by omega⟩

end

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Decimal
