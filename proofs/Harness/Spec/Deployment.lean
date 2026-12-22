import Kernel.Spec.Guarantees.ConfiguredCheck

/-! The code layout fixes the width of both host fields and the second CA slot. The first CA
stays fixed. -/
namespace Harness.Spec

open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false

/-- The operator chooses the trusted second root and the logical HTTPS host.
The TCP port belongs to the physical destination, independent of the HTTPS port. -/
class Deployment where
  destination : Destination
  host : List UInt8
  anchor : List UInt8
  hostLength : host.length = 14
  anchorLength : anchor.length = 525
  hostValid : ∀ b ∈ host, (97 ≤ b ∧ b ≤ 122) ∨ (48 ≤ b ∧ b ≤ 57) ∨ b = 45 ∨ b = 46

namespace Deployment

def Permitted (d : Deployment) : Prop :=
  Kernel.Spec.Guarantees.Permitted d.destination

variable [deployment : Deployment]

/-- The service loads three words from its read-only socket configuration.
The first six bytes are filled with the device MAC at run time. -/
def routerPrefix : BitVec 16 :=
  destination.router.b1.toBitVec ++ destination.router.b0.toBitVec

def firstWord : BitVec 64 := routerPrefix ++ (0#48)

def middleWord : BitVec 64 :=
  let r := destination.router
  destination.localIp.toBitVec ++
    (r.b5.toBitVec ++ r.b4.toBitVec ++ r.b3.toBitVec ++ r.b2.toBitVec)

def lastWord : BitVec 64 :=
  (0#16) ++ destination.peerPort.toBitVec ++ destination.peerIp.toBitVec

def octet (v : BitVec 64) (i : Nat) : UInt8 := (v >>> (8*i)).toNat.toUInt8

theorem hostNonzero {b : UInt8} (member : b ∈ host) : b ≠ 0 := by
  intro h
  subst b
  have valid := hostValid 0 member
  simp at valid

end Deployment
end Harness.Spec
