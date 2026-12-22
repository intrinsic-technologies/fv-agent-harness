import Harness.Spec.Agent.Handoff

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false

namespace JobChannel.HTTPS.Agent
open X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Layout
open Harness.Spec.Runtime Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution Kernel.Spec.PacketFilter
open Kernel.Spec.Guarantees Kernel.Spec.PageTable Kernel.Spec.Elf

namespace Page

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩
def octets (m : MacAddr) : ByteArray := ⟨#[m.b0,m.b1,m.b2,m.b3,m.b4,m.b5]⟩
def layout (d : ByteArray) (m : MacAddr) :=
  d ++ zeros (1056-d.size) ++ octets m ++ zeros 3034

def absent : ByteArray := ⟨#[1,0,0,0]⟩
def card (p : ByteArray) : MacAddr :=
  ⟨baByte p 1056,baByte p 1057,baByte p 1058,baByte p 1059,baByte p 1060,baByte p 1061⟩

structure Launch where
  id : ByteArray
  headerValue : ByteArray
  guest : MacAddr

/-- The page carries only the version and network address. All reserved bytes
must be zero. -/
def network (p : ByteArray) : Bool :=
  decide (p = layout absent (card p)) && (card p).isValidUnicast

def tokenByte (b : UInt8) : Bool :=
  (65 ≤ b && b ≤ 90) || (97 ≤ b && b ≤ 122) || (48 ≤ b && b ≤ 57) ||
    b == 45 || b == 46 || b == 95

def validToken (file : ByteArray) : Bool :=
  decide (1 ≤ file.size ∧ file.size ≤ 1024) &&
    (List.range file.size).all (fun i => tokenByte (baByte file i))

/-- No identifier is supplied in the network page. The peer relation is scoped
to the run under consideration. -/
def fields (file : ByteArray) (mac : MacAddr) : Launch :=
  ⟨ByteArray.empty,file,mac⟩

def parse (p file : ByteArray) : Option Launch :=
  if network p && validToken file then some (fields file (card p)) else none

def consume (p file : ByteArray) := (parse p file,zeros 4096)

def delivered (m : MacAddr) (online : Bool) (file : ByteArray) :=
  if online &&
      MacAddr.isValidUnicast m && validToken file then some (fields file m) else none

abbrev Machine := Harness.Spec.Runtime.Run large

def launch (r : Machine) (k : Nat) :=
  consume (ramReadBytes (r.state k).cpu.external privatePage.base 4096) (r.world.payload 3)

def offline (r : Machine) (out : NicResult) : Prop :=
  out ≠ .online ∨ MacAddr.isValidUnicast r.world.deviceMac = false ∨
    validToken (r.world.payload 3) = false

structure Entered (r : Machine) (k : Nat) (out : NicResult) : Prop where
  ready : Open (r.state k).cpu.external
  mac : r.world.netCfg = {deployment.destination.filter with nicMac := r.world.deviceMac}
  start : FirstUser r.state k
  slot : (r.state k).cpu.CR3 = c6iMetalLayout.slotPml4 0
  status : PublishedStatus r.state r.obs k (decide (out = .online))
  handoff : launch r k =
    (delivered r.world.deviceMac (decide (out = .online)) (r.world.payload 3),zeros 4096)
  scrub : ∀ i : Fin 4096, PhysicalMemory.read (r.state k).cpu.external
    (Kernel.Spec.Statement.bootScratch.base + BitVec.ofNat 64 i.val) = some 0

end Page
end JobChannel.HTTPS.Agent
