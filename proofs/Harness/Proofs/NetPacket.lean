import Harness.Proofs.NetTrace
import Harness.Proofs.SpecSupport.IngressFilterBits

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

namespace Net
open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

variable {f : ByteArray} {cfg : FilterConfig} {fp cp : Word}

def le2 (a b : UInt8) : BitVec 16 :=
  a.toBitVec.setWidth 16 ||| (b.toBitVec.setWidth 16 <<< 8)

def le4 (a b c d : UInt8) : BitVec 32 :=
  a.toBitVec.setWidth 32 ||| (b.toBitVec.setWidth 32 <<< 8) |||
    (c.toBitVec.setWidth 32 <<< 16) ||| (d.toBitVec.setWidth 32 <<< 24)

def macAt (cfg : FilterConfig) (i : Nat) : UInt8 :=
  [cfg.nextHopMac.b0,cfg.nextHopMac.b1,cfg.nextHopMac.b2,cfg.nextHopMac.b3,
   cfg.nextHopMac.b4,cfg.nextHopMac.b5,cfg.nicMac.b0,cfg.nicMac.b1,cfg.nicMac.b2,
   cfg.nicMac.b3,cfg.nicMac.b4,cfg.nicMac.b5].getD i 0

def here (a : Word) (i : Nat) := a + BitVec.ofNat 64 i
def span (a : Word) (n : Nat) (x : Word) := a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n

structure Load (m : Ram) (a : Word) {n : Nat} (v : BitVec n) : Prop where
  backed : Backed m a (n/8)
  val : memLoad m a n = v

structure Buffer (m : Ram) (a : Word) (n : Nat) (src : Nat → UInt8) : Prop where
  backed : Backed m a n
  val : ∀ i < n, m[here a i]? = some (src i)

variable {mem mem' : Ram} {src : Nat → UInt8}

theorem Buffer.slice (b : Buffer mem a n src) (i len : Nat) (hi : i+len ≤ n) (pos : 0 < len) :
    Backed mem (here a i) len := by
  have e : (here a i).toNat = a.toNat + i := b.backed.addr (by omega)
  have lo := b.backed.lo
  have up := b.backed.hi
  refine ⟨by omega,by omega,?_⟩
  intro j hj
  rw [here,BitVec.add_assoc,← BitVec.ofNat_add]
  exact b.backed.live _ (by omega)

theorem Buffer.byte (b : Buffer mem a n src) (i : Nat) (hi : i < n) :
    Load mem (here a i) (src i).toBitVec := by
  refine ⟨b.slice i 1 hi (by decide),?_⟩
  have one (p : Word) : memLoad mem p 8 = (memByte mem p).toBitVec := by
    change 0 ||| (BitVec.ofNat 8 (memByte mem (p + 0)).toNat <<< 0) = _
    simp
  rw [one]
  change (mem[here a i]?.getD 0).toBitVec = _
  rw [b.val _ hi]; rfl

theorem Buffer.read (b : Buffer mem a n src) (i j : Nat) (hi : i+j < n) :
    memByte mem (here a i + BitVec.ofNat 64 j) = src (i+j) := by
  rw [here,BitVec.add_assoc,← BitVec.ofNat_add]
  change mem[here a (i+j)]?.getD 0 = _
  rw [b.val _ hi]; rfl

theorem Buffer.half (b : Buffer mem a n src) (i : Nat) (hi : i+2 ≤ n) :
    Load mem (here a i) (le2 (src i) (src (i+1))) := by
  refine ⟨b.slice i 2 hi (by decide),?_⟩
  unfold memLoad
  rw [show List.range (16/8) = [0,1] by rfl]
  simp only [List.foldl_cons,List.foldl_nil,b.read i 0 (by omega),b.read i 1 (by omega)]
  have extend (x : UInt8) : BitVec.ofNat 16 x.toNat = x.toBitVec.setWidth 16 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  simp [extend,le2]

theorem Buffer.word (b : Buffer mem a n src) (i : Nat) (hi : i+4 ≤ n) :
    Load mem (here a i) (le4 (src i) (src (i+1)) (src (i+2)) (src (i+3))) := by
  refine ⟨b.slice i 4 hi (by decide),?_⟩
  unfold memLoad
  rw [show List.range (32/8) = [0,1,2,3] by rfl]
  simp only [List.foldl_cons,List.foldl_nil,b.read i 0 (by omega),b.read i 1 (by omega),
    b.read i 2 (by omega),b.read i 3 (by omega)]
  have extend (x : UInt8) : BitVec.ofNat 32 x.toNat = x.toBitVec.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
  simp [extend,le4]

structure Packet (m : Ram) (fp cp : Word) (cfg : FilterConfig) (f : ByteArray) : Prop where
  frame : Buffer m fp f.size (PacketFilter.byteAt f)
  mac : Buffer m cp 12 (macAt cfg)
  localIp : Load m (cp+12) cfg.localIpBe.toBitVec
  provider : Load m (cp+16) cfg.providerIpBe.toBitVec
  port : Load m (cp+20) cfg.providerPort.toBitVec

def dataBytes (fp cp : Word) (f : ByteArray) (x : Word) :=
  span fp f.size x ∨ span cp 22 x

def Available (r : KernelRun) (k : Nat) (fp cp : Word) (cfg : FilterConfig) (f : ByteArray)
    (P : Word → Prop) : Prop :=
  ∀ {l}, Trace r k l P → Packet (M r l) fp cp cfg f

theorem Available.next (a : Available r k fp cp cfg f P) (tr : Trace r k l noneAt) :
    Available r l fp cp cfg f P := fun t => a (tr.beforeStep t)

theorem Available.read (a : Available r k fp cp cfg f P) (tr : Trace r k l noneAt) :
    Packet (M r l) fp cp cfg f := a tr.free

theorem Available.only (a : Available r k fp cp cfg f P) :
    Available r k fp cp cfg f noneAt := fun t => a t.free

theorem Buffer.copy (b : Buffer mem a n src)
    (keep : ∀ x, span a n x → mem'[x]? = mem[x]?) : Buffer mem' a n src := by
  have eq (i : Nat) (hi : i < n) : mem'[here a i]? = some (src i) := by
    rw [keep _ (by unfold span here; rw [b.backed.addr hi]; omega)]
    exact b.val i hi
  exact ⟨⟨b.backed.lo,b.backed.hi,fun i hi => by rw [show mem'[a + BitVec.ofNat 64 i]? = _ from eq i hi]; rfl⟩,eq⟩

theorem Load.copy (b : Load mem a v)
    (keep : ∀ x, span a (n/8) x → mem'[x]? = mem[x]?) : Load mem' a v := by
  have e (i : Nat) (hi : i < n/8) := keep (a + BitVec.ofNat 64 i)
    (by unfold span; rw [b.backed.addr hi]; omega)
  refine ⟨⟨b.backed.lo,b.backed.hi,fun i hi => by rw [e i hi]; exact b.backed.live i hi⟩,
    Eq.trans (memLoad_congr ?_) b.val⟩
  intro i hi
  simp only [memByte,PhysicalMemory.read]
  rw [e i hi]

structure StoredPacket (r : KernelRun) (k : Nat) (fp cp : Word) (cfg : FilterConfig)
    (f : ByteArray) (P : Word → Prop) : Prop where
  initial : Packet (M r k) fp cp cfg f
  apart : ∀ x, dataBytes fp cp f x → ¬ P x
  device : ∀ x, dataBytes fp cp f x → (Boot.card r.world.deviceMac).writable x → ∀ l, Trace r k l P → Stable r k l x

theorem StoredPacket.available (s : StoredPacket r k fp cp cfg f P) (o : Ordinary r) :
    Available r k fp cp cfg f P := by
  intro l tr
  have keep (x) (hx : dataBytes fp cp f x) := tr.same o (s.apart x hx) (fun e => s.device x hx e l tr)
  have b := s.initial
  have hi := b.mac.backed.hi
  unfold ceiling at hi
  have add (i : Nat) (h : i ≤ 20) : (here cp i).toNat = cp.toNat + i := by
    rw [here,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (a := i) (by omega),
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨b.frame.copy (fun x h => keep x (.inl h)),b.mac.copy (fun x h => keep x (.inr ?_)),
    b.localIp.copy (fun x h => keep x (.inr ?_)),b.provider.copy (fun x h => keep x (.inr ?_)),
    b.port.copy (fun x h => keep x (.inr ?_))⟩
  · unfold span at *; omega
  · have e : (cp+12).toNat = cp.toNat+12 := add 12 (by decide)
    unfold span at h ⊢; omega
  · have e : (cp+16).toNat = cp.toNat+16 := add 16 (by decide)
    unfold span at h ⊢; omega
  · have e : (cp+20).toNat = cp.toNat+20 := add 20 (by decide)
    unfold span at h ⊢; omega

def answer (b : Bool) : Word := if b then 1 else 0

structure Returned (r : KernelRun) (k l : Nat) (root sp ret : Word) (P : Word → Prop)
    (b : Bool) : Prop where
  dest : Reached r l root ret
  trace : Trace r k l P
  ptr : R r l 4 = sp + 8
  val : R r l 0 = answer b

theorem Returned.exactly {b : Bool} (h : Returned r k l root sp ret P b) :
    (R r l 0 = 1 ↔ b = true) ∧ (R r l 0 = 0 ↔ b = false) := by
  rw [h.val]; cases b <;> decide

theorem Returned.prepend {b : Bool} (t : Trace r k l noneAt) (h : Returned r l u root sp ret P b) :
    Returned r k u root sp ret P b :=
  ⟨h.dest,t.beforeStep h.trace,h.ptr,h.val⟩

end Net
end JobChannel.HTTPS.Agent.Low
