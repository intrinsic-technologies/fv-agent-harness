import Harness.Proofs.ProcessTransportRecvCallback
import Harness.Proofs.ProcessTransportRecvClassify
import Harness.Proofs.ProcessTransportRecvReturn

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Proofs.Headline.Transport
open Kernel.Spec.PacketFilter
local notation "Fr" => Launch.Machine.Frame

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t root a b u : X86.State σ} {n k : Nat} {vs : List Word}
    {z : Socket} {p : Peer} {cfg : FilterConfig}
    {env : Secure.Environment σ} {value : Clock.Reading}

structure Input (s : X86.State σ) (vs : List Word) : Prop where
  frame : Fr s 0xddc 41 vs
  buf : WritableRange s (gpr s 7) (gpr s 6).toNat
  low : 0x100060130 ≤ (gpr s 7).toNat
  away : (gpr s 7).toNat + (gpr s 6).toNat ≤ floor ∨
    (stackPtr s).toNat + 8*vs.length ≤ (gpr s 7).toNat

structure Loop (root s : X86.State σ) (i : Nat) (vs : List Word) : Prop where
  frame : Fr s i 36 (savedWords root vs)
  depth : (stackPtr s).toNat + 40 = (stackPtr root).toNat
  r13 : gpr s 13 = gpr root 13
  buf : WritableRange s (gpr s 14) (gpr s 15).toNat
  low : 0x100060130 ≤ (gpr s 14).toNat
  away : Apart s (savedWords root vs)
  pointer : gpr s 14 = gpr root 7
  capacity : gpr s 15 = gpr root 6

theorem Input.first [Separate σ] [StackModel σ] (h : Input root vs) :
    ∃ s t a, Start root s 36 vs ∧ CertClockCall s t a 0xdf5 ∧ CertWalk root a ∧
      Binary.Change root a floor (stackPtr root).toNat := by
  obtain ⟨s,head⟩ := start (n := 36) h.frame
  obtain ⟨t,a,c⟩ := initialSample (n := 30) head.frame
  have depth := head.depth
  exact ⟨s,t,a,head,c,head.path.join c.cert,
    head.delta.then (c.delta.expand c.room (by omega))⟩

theorem Input.loop [Separate σ] [StackModel σ] (h : Input root vs)
    (head : Start root s 36 vs) (c : CertClockCall s t a 0xdf5)
    (edge : env.syscall a b) (reply : Clock.Response a b value)
    (reach : Reach cfg z) (net : NetworkAt root cfg z p) :
    ∃ u, Initialized env s a b u 36 (savedWords root vs) value ∧
      Binary.Change root u floor (stackPtr root).toNat ∧
      Loop root u 0xe06 vs ∧ NetworkAt u cfg z p := by
  obtain ⟨u,init⟩ := initialized head.frame c edge reply
  have depth := head.depth
  have d := head.delta.then (init.delta.expand c.room (by omega))
  have ptr := init.dst.trans head.buf
  have cap := init.cap.trans head.cap
  refine ⟨u,init,d,⟨init.frame,by rw [init.sp]; exact depth,init.saved.trans head.r13,
    ?_,?_,?_,ptr,cap⟩,net.above reach d (by decide)⟩
  · rw [ptr,cap]
    exact h.buf.move d
  · rw [ptr]
    exact h.low
  · rw [Apart,init.sp,ptr,cap]
    have apart := h.away
    simp only [savedWords,List.length_cons]
    omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.Recv

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.Harness.Spec.Headline
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s entry v t : Slot.CPU}

theorem fromLibrary (args : bioArguments entry s) (here : Http.Cpu.At s 0x1685)
    (live : Slot.Backed s.external.ram) :
    (stackTop s).toNat < memoryLimit Slot.Mem ∧ SafeReturn (stackTop s) ∧
      ∃ a b c, Sampling s a b c (stackTop s) := by
  obtain ⟨frame,code⟩ := callbackFrame (n := 45) args (.inr rfl) here live (by decide)
  obtain ⟨limit,safe,_⟩ := libraryReturn code
  exact ⟨limit,safe,sampling frame⟩

theorem ReceiveCall.input (h : ReceiveCall s v t 41 (stackTop s))
    (args : bioArguments entry s) (ip : s.RIP = pcAt ServiceSite.receiveBlock)
    (d : Binary.Change s t ((stackPtr s).toNat-72) (stackPtr s).toNat) :
    Recv.Input t (pcAt 0x16e4 :: Bio.saved s (stackTop s)) := by
  obtain ⟨room,low,away⟩ := receiveArea args ip
  refine ⟨h.point,by rw [h.dst,h.cap]; exact room.move d,by rw [h.dst]; exact low,?_⟩
  rw [h.dst,h.cap]
  have depth := h.depth
  change _ ∨ (stackPtr t).toNat + 8 * 5 ≤ _
  omega

end JobChannel.HTTPS.Agent.ServiceElf.Transport.RecvBlock
