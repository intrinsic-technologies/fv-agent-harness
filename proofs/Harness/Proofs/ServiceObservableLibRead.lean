import Harness.Proofs.ServiceObservableLibCompare
import Harness.Proofs.ServiceObservableLibLength
import Harness.Proofs.ServiceObservableLibWrite

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
open ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Spec.Headline (mbedCode)
open ToolsArgs (libSpill Returned CStringAt)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {s t : Slot.CPU} {bs xs ys : Bytes} {i : Nat} {ra x v : Word} {c : Region}

structure Source (s : Slot.CPU) (x : Word) (bs : Bytes) : Prop where
  data : ByteSource s x bs
  bound : x.toNat + bs.length ≤ 2^64
  separate : x.toNat + bs.length ≤ (stackPtr s).toNat-8 ∨ (stackPtr s).toNat ≤ x.toNat

theorem Source.spill (h : Source s x bs) (p : Fr s i 1 [ra])
    (m : t.external = libSpill s) : ByteSource t x bs := by
  have d := copySpill p m
  rcases h.separate with low | high
  · exact h.data.move d low (by have := (stackPtr s).isLt; omega)
  · exact h.data.higher d high h.bound

structure ReadEffect (s t : Slot.CPU) (v : Word) : Prop where
  walk : CertWalk s t
  saved : Kept s t
  ready : ReadyToStep t
  ip : t.RIP = stackTop s
  sp : stackPtr t = stackPtr s + 8
  value : gpr t 0 = v
  delta : Binary.Change s t ((stackPtr s).toNat-8) (stackPtr s).toNat

theorem readEffect (p : Fr s i 1 [ra]) (ret : Returned c s t (libSpill s) v)
    (walk : CertWalk s t) : ReadEffect s t v :=
  ⟨walk,ret.saved,ret.ready,ret.rip,ret.sp,ret.value,copySpill p ret.mem⟩

theorem ReadEffect.same (h : ReadEffect s t v) (p : Fr s i 1 [ra]) : SameTransport s t := by
  have high : Binary.floor+8 ≤ (stackPtr s).toNat := p.bank.free.1
  intro a inside
  have low : a.toNat < Binary.floor := by
    rcases inside with left | right
    · exact Nat.lt_of_lt_of_le left.2 (by decide)
    · exact Nat.lt_of_lt_of_le right.2 (by decide)
  exact h.delta.other a (.inl (by omega))

theorem strlen (p : Fr s 0xc8 1 [ra]) (caller : mbedCode ra)
    (src : Source s (gpr s 7) (xs ++ [0])) (clean : 0 ∉ xs) :
    ∃ t, ReadEffect s t (BitVec.ofNat 64 xs.length) := by
  obtain ⟨limit,safe,_⟩ := libraryReturn caller
  have l := spillLayout Ulib.strlenFound p limit
  obtain ⟨t,ret,walk⟩ := certStrlenRet (xs := xs) (p.site Ulib.strlenFound) l
    (fun _ m => ⟨src.spill p m,clean⟩) (by rw [p.bank.top]; exact safe)
  exact ⟨t,readEffect p ret walk⟩

theorem memcmp (p : Fr s 0x9e 1 [ra]) (caller : mbedCode ra)
    (left : Source s (gpr s 7) xs) (right : Source s (gpr s 6) ys)
    (len : (gpr s 2).toNat = xs.length) (eq : xs.length = ys.length) :
    ∃ t r, ReadEffect s t ((r : BitVec 32).setWidth 64) ∧ (r = 0 ↔ xs = ys) := by
  obtain ⟨limit,safe,_⟩ := libraryReturn caller
  have l := spillLayout Ulib.memcmpFound p limit
  have count : gpr s 2 = BitVec.ofNat 64 xs.length := by rw [← len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have ok : SafeReturn (stackTop s) := by rw [p.bank.top]; exact safe
  obtain ⟨t,r,ret,walk,iff⟩ := certMemcmpRet (xs := xs) (ys := ys) ok (p.site Ulib.memcmpFound) l
    (fun _ m => ⟨left.spill p m,right.spill p m⟩) count (by rw [← len]; exact (gpr s 2).isLt) eq
  exact ⟨t,r,readEffect p ret walk,iff⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
