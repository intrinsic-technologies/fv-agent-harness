import Harness.Proofs.FamilyChoice
import X86Proofs.Program.ReadWrite.Store

set_option autoImplicit false
namespace Harness.Proofs.DeploymentBytes
open X86Proofs
open Harness.Spec.Deployment (firstWord middleWord lastWord routerPrefix destination)

private theorem low {m n : Nat} (x : BitVec m) (y : BitVec n) (i : Nat)
    (h : 8*i + 8 ≤ n) : storedByte (x ++ y) i = storedByte y i := by
  rw [storedByte_extractLsb', storedByte_extractLsb' y]
  apply congrArg (fun v : BitVec 8 => storedByte v 0)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  split <;> first | rfl | omega

private theorem high {m n : Nat} (x : BitVec m) (y : BitVec n) (i k : Nat)
    (h : 8*i = n + 8*k) : storedByte (x ++ y) i = storedByte x k := by
  rw [storedByte_extractLsb', storedByte_extractLsb' x]
  apply congrArg (fun v : BitVec 8 => storedByte v 0)
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and]
  split <;> first | rfl | omega | (congr 1; omega)

private theorem single (b : UInt8) : storedByte b.toBitVec 0 = b := by
  apply UInt8.toNat_inj.mp
  simp [storedByte]

private theorem bottom {n : Nat} (v : BitVec n) (b : UInt8) :
    storedByte (v ++ b.toBitVec) 0 = b :=
  (low v b.toBitVec 0 (by decide)).trans (single b)

private theorem nextByte {n : Nat} (v : BitVec n) (b : UInt8) (i : Nat) :
    storedByte (v ++ b.toBitVec) (i+1) = storedByte v i :=
  high v b.toBitVec (i+1) i (by omega)

private def routerSuffix (r : Kernel.Spec.PacketFilter.MacAddr) : BitVec 32 :=
  r.b5.toBitVec ++ r.b4.toBitVec ++ r.b3.toBitVec ++ r.b2.toBitVec

theorem upperRouter (i : Nat) : storedByte firstWord (6+i) = storedByte routerPrefix i :=
  high routerPrefix (0#48) (6+i) i (by omega)

theorem router0 : storedByte routerPrefix 0 = destination.router.b0 :=
  bottom destination.router.b1.toBitVec destination.router.b0

theorem router1 : storedByte routerPrefix 1 = destination.router.b1 :=
  (nextByte destination.router.b1.toBitVec destination.router.b0 0).trans (single _)

private theorem routerTail (i : Nat) (h : i < 4) :
    storedByte middleWord i = storedByte (routerSuffix destination.router) i :=
  low destination.localIp.toBitVec (routerSuffix destination.router) i (by omega)

theorem router2 : storedByte middleWord 0 = destination.router.b2 := by
  rw [routerTail 0 (by decide), routerSuffix]
  exact bottom _ _

theorem router3 : storedByte middleWord 1 = destination.router.b3 := by
  rw [routerTail 1 (by decide), routerSuffix, nextByte _ _ 0]
  exact bottom _ _

theorem router4 : storedByte middleWord 2 = destination.router.b4 := by
  rw [routerTail 2 (by decide), routerSuffix, nextByte _ _ 1, nextByte _ _ 0]
  exact bottom _ _

theorem router5 : storedByte middleWord 3 = destination.router.b5 := by
  rw [routerTail 3 (by decide), routerSuffix, nextByte _ _ 2, nextByte _ _ 1, nextByte _ _ 0]
  exact single _

theorem localAddress (i : Fin 4) :
    storedByte middleWord (4+i.val) = storedByte destination.localIp.toBitVec i.val :=
  high destination.localIp.toBitVec (routerSuffix destination.router) (4+i.val) i.val (by omega)

theorem peerAddress (i : Fin 4) :
    storedByte lastWord (0+i.val) = storedByte destination.peerIp.toBitVec i.val := by
  rw [Nat.zero_add]
  exact low ((0#16) ++ destination.peerPort.toBitVec) destination.peerIp.toBitVec i.val (by omega)

theorem peerPort (i : Fin 2) :
    storedByte lastWord (4+i.val) = storedByte destination.peerPort.toBitVec i.val :=
  (high ((0#16) ++ destination.peerPort.toBitVec) destination.peerIp.toBitVec
    (4+i.val) i.val (by omega)).trans (low (0#16) destination.peerPort.toBitVec i.val (by omega))

end Harness.Proofs.DeploymentBytes
