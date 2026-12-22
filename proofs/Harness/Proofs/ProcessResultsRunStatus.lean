import Harness.Proofs.ProcessResultsRunSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessResults.Run
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Headline Harness.Spec.Runtime
open _root_.JobChannel.Harness
open Harness.Proofs.ProcessDisclosure
open ResultIO (Event Row)
open ToolsEffects (body1c35 body1c35Found body1e7f body1e7fFound body2000 body2000Found)
variable {s t u origin : CPU} {a : Tools.Action} {f : Frame}

private theorem byteValue (m : Mem) (x : Word) :
    (memLoad m x 8).toNat = (memByte m x).toNat := by
  change (0#8 ||| BitVec.ofNat 8 (memByte m (x + 0)).toNat <<< (0:Nat)).toNat = _
  rw [show x + 0 = x by simp,BitVec.shiftLeft_zero,BitVec.zero_or]
  exact Nat.mod_eq_of_lt (memByte m x).toNat_lt

private theorem lowHalf (m : Mem) (x : Word) :
    memLoad m x 16 = (memLoad m x 32).setWidth 16 := by
  have high (v : BitVec 16) (n : Nat) (big : 16 ≤ n) : v <<< n = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [show ¬ n ≤ i by omega]
  have le : 16 ≤ 32 := by decide
  unfold memLoad
  rw [show List.range (16 / 8) = [0,1] from rfl,show List.range (32 / 8) = [0,1,2,3] from rfl]
  simp only [List.foldl_cons,List.foldl_nil,BitVec.setWidth_or,BitVec.setWidth_shiftLeft_of_le le,
    BitVec.setWidth_ofNat_of_le le,high _ (8*2) (by decide),high _ (8*3) (by decide)]
  simp

variable {m : Mem} {x : Word} {v : Nat}

theorem signalTest (small : v < 2^32) (load : memLoad m x 32 = BitVec.ofNat 32 v) :
    (memLoad m x 8 &&& 127) = 0 ↔ v % 128 = 0 := by
  have eq := Binary.word32 m x
  rw [load,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,read32] at eq
  rw [← BitVec.toNat_inj,BitVec.toNat_and,byteValue]
  change (memByte m x).toNat &&& (2^7-1) = 0 ↔ _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem exitByte (small : v < 2^32) (load : memLoad m x 32 = BitVec.ofNat 32 v) :
    (memLoad m (x+1) 8).toNat = v / 256 % 256 := by
  have eq := Binary.word32 m x
  rw [load,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,read32] at eq
  rw [byteValue]
  have hlo := (memByte m x).toNat_lt
  have hhi := (memByte m (x+1)).toNat_lt
  omega

theorem statusZero (small : v < 2^32) (load : memLoad m x 32 = BitVec.ofNat 32 v) :
    memLoad m x 16 = 0 ↔ v % 65536 = 0 := by
  rw [lowHalf,load,← BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] <;> rfl

theorem signalValue (small : v < 2^32) (load : memLoad m x 32 = BitVec.ofNat 32 v) :
    (memLoad m x 32 &&& 127).toNat = v % 128 := by
  rw [load,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  exact Nat.and_two_pow_sub_one_eq_mod v 7

theorem literalAppend (a b : String) : literal (a ++ b) = literal a ++ literal b := by
  change (a.toByteArray ++ b.toByteArray).data.toList = a.toByteArray.data.toList ++ b.toByteArray.data.toList
  rw [ByteArray.data_append,Array.toList_append]

def reason (status : Nat) : Bytes :=
  if status % 128 = 0 then literal " exited with status " else literal " killed by signal "

def number (status : Nat) : Nat :=
  if status % 128 = 0 then status / 256 % 256 else status % 128

theorem reportBytes (child status : Nat) :
    ResultIO.exitReport child status =
      literal "[pid " ++ literal (toString child) ++ reason status ++
        literal (toString (number status)) ++ literal "]\n" := by
  unfold ResultIO.exitReport number reason
  by_cases h : status % 128 = 0 <;> simp only [h,ite_true,ite_false,literalAppend,List.append_assoc]

end JobChannel.HTTPS.Agent.ProcessResults.Run
