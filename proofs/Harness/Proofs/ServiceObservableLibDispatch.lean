import Harness.Proofs.ServiceObservableLibEffects

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
open ServiceElf.Transport
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu
open _root_.Harness.Spec.Headline (mbedCode)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
local notation "Fr" => Launch.Machine.Frame

variable {s t : Slot.CPU} {bs : Bytes} {i top : Nat} {ra v : Word} {read : Bool}

structure Frame (s : Slot.CPU) (i top : Nat) : Prop where
  call : Fr s i 1 [stackTop s]
  caller : mbedCode (stackTop s)
  room : globalEnd + 8 ≤ (stackPtr s).toNat
  upper : (stackPtr s).toNat ≤ top

structure Destination (s : Slot.CPU) (bs : Bytes) (top : Nat) (read : Bool) : Prop where
  range : WriteRange s bs
  bound : (gpr s 7).toNat + bs.length ≤ top
  within : PrivateRange (gpr s 7).toNat ((gpr s 7).toNat+bs.length) ∨
    (read = true ∧ 0x10016067c ≤ (gpr s 7).toNat ∧ (gpr s 7).toNat + bs.length ≤ inEnd)

structure Completed (s t : Slot.CPU) (top : Nat) (read : Bool) : Prop where
  walk : CertWalk s t
  saved : Kept s t
  ready : ReadyToStep t
  ip : t.RIP = stackTop s
  back : mbedCode t.RIP
  sp : stackPtr t = stackPtr s + 8
  same : SameTransport s t
  flags : SameFlags s t
  footprint : ReadDelta s t top
  ordinary : read = false → Delta s t top

theorem ReadEffect.complete (h : ReadEffect s t v) (f : Frame s i top) :
    Completed s t top read := by
  obtain ⟨d,flags⟩ := h.service f.room f.upper
  exact ⟨h.walk,h.saved,h.ready,h.ip,by rw [h.ip]; exact f.caller,
    h.sp,h.same f.call,flags,d.forRead,fun _ => d⟩

theorem WriteEffect.complete (h : WriteEffect s t bs) (f : Frame s i top)
    (dest : Destination s bs top read) : Completed s t top read := by
  have high : deadlineAddr.toNat + 8 ≤ (stackPtr s).toNat :=
    Nat.le_trans (by decide : deadlineAddr.toNat + 8 ≤ globalEnd + 8) f.room
  have dst : deadlineAddr.toNat ≤ (gpr s 7).toNat := by
    have within := dest.within
    unfold PrivateRange at within
    change 0x100060118 ≤ _
    omega
  refine ⟨h.walk,h.saved,h.ready,h.ip,by rw [h.ip]; exact f.caller,
    h.sp,h.same high dst,?_,?_,?_⟩
  all_goals rcases dest.within with inside | ⟨eq,inp⟩
  · exact (h.service f.room f.upper inside dest.bound).2
  · exact (h.read f.room f.upper inp).2
  · exact (h.service f.room f.upper inside dest.bound).1.forRead
  · exact (h.read f.room f.upper inp).1
  · exact fun _ => (h.service f.room f.upper inside dest.bound).1
  · rw [eq]; intro no; contradiction

inductive Primitive (s : Slot.CPU) (top : Nat) (read : Bool) : Prop where
  | copy (frame : Frame s 0x1f top) (bytes : Bytes)
      (dst : Destination s bytes top read) (src : Source s (gpr s 6) bytes)
      (count : (gpr s 2).toNat = bytes.length)
      (apart : (gpr s 6).toNat + bytes.length ≤ (gpr s 7).toNat ∨
        (gpr s 7).toNat + bytes.length ≤ (gpr s 6).toNat)
  | fill (frame : Frame s 0x82 top) (bytes : Bytes)
      (dst : Destination s bytes top read) (count : (gpr s 2).toNat = bytes.length)
      (data : ∀ b ∈ bytes, b.toBitVec = octet s 6)
  | compare (frame : Frame s 0x9e top) (xs ys : Bytes)
      (left : Source s (gpr s 7) xs) (right : Source s (gpr s 6) ys)
      (len : (gpr s 2).toNat = xs.length) (eq : xs.length = ys.length)
  | length (frame : Frame s 0xc8 top) (xs : Bytes)
      (src : Source s (gpr s 7) (xs ++ [0])) (clean : 0 ∉ xs)

theorem Primitive.run (h : Primitive s top read) : ∃ t, Completed s t top read := by
  cases h with
  | copy f bs dst src count apart =>
    obtain ⟨u,path⟩ := memcpy f.call f.caller dst.range src.data count src.separate apart src.bound
    exact ⟨u,path.complete f dst⟩
  | fill f bs dst count data =>
    obtain ⟨u,path⟩ := memset f.call f.caller dst.range count data
    exact ⟨u,path.complete f dst⟩
  | compare f xs ys left right len eq =>
    obtain ⟨u,_,path,_⟩ := memcmp f.call f.caller left right len eq
    exact ⟨u,path.complete f⟩
  | length f xs src clean =>
    obtain ⟨u,path⟩ := strlen f.call f.caller src clean
    exact ⟨u,path.complete f⟩

end JobChannel.HTTPS.Agent.ServiceElf.Secure.Library
