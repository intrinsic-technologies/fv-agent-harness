import Harness.Proofs.ServiceHttpTrailing
import Harness.Proofs.ServiceHttpFraming

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open Secure (Environment)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    [DataModel σ] {s t u : X86.State σ} {n k i j : Nat} {h : Fields}
    {xs pre : Bytes} {bs : List Bytes} {env : Environment σ}
    {ys : Bytes} {c : UInt8} {b : Option UInt8}

structure BodySlots (s t : X86.State σ) : Prop where
  out : slot64 t 88 = slot64 s 88
  size : slot32 t 64 = slot32 s 64
  used : slot32 t 68 = slot32 s 68
  count : metaCount t = metaCount s

omit [Bindings] trans event [MemoryModel σ] [DataModel σ] in
theorem BodySlots.then (h : BodySlots s t) (p : BodySlots t u) : BodySlots s u :=
  ⟨p.out.trans h.out,p.size.trans h.size,p.used.trans h.used,p.count.trans h.count⟩

theorem Local.body (p : Local s t j 0) (q : FrameAt s i) : BodySlots s t :=
  ⟨(p.slot q 88).2,(p.slot q 64).1,(p.slot q 68).1,p.count⟩

omit [Bindings] in
theorem rawBound (bound : pre.length ≤ bodyMax) : rawPtr.toNat + pre.length ≤ 0x1013e7db0 :=
  Nat.le_trans (Nat.add_le_add_left bound _) (by decide)

theorem Local.raw (p : Local s t j k) (bytes : Resident s.external rawPtr pre)
    (bound : pre.length ≤ bodyMax) : Resident t.external rawPtr pre :=
  p.ch.resident bytes (Nat.le_trans (rawBound bound) (by decide)) (by decide)

def OneByte (xs : Bytes) (bs : List Bytes) (b : Option UInt8) (ys : Bytes) :=
  ∀ more metadata, Http.take ⟨xs,bs ++ more,metadata⟩ =
    b.map fun x => (x, (⟨ys,more,metadata⟩ : Input))

omit [Bindings] in
theorem OneByte.streamEq (h : OneByte xs bs (some c) ys) :
    xs ++ bs.flatten = c :: ys := by
  have eq := h [] 0
  rw [List.append_nil,Option.map_some] at eq
  simpa only [stream,List.flatten_nil,List.append_nil] using take_stream eq

omit [Bindings] in
theorem readSign (b : Option UInt8) : ((readWord b).setWidth 32).msb = !b.isSome := by
  cases b with
  | none => rfl
  | some c => exact (show ∀ v : UInt8, ((readWord (some v)).setWidth 32).msb = false by decide) c

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
