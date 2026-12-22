import Harness.Proofs.ProcessTransportCursorLib
import Harness.Proofs.ServiceHistoryFrame

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (CertStep SafeEdge SiteAt certRecord)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t : X86.State σ} {x : Word} {n i : Nat} {c : Region}

structure CertPut (s t : X86.State σ) (j : Nat) (x : Word) {n : Nat} (v : BitVec n) : Prop
    extends Binary.PutBlock s t j x v where
  cert : CertStep s t

structure CertPush (s t : X86.State σ) (j : Nat) (v : Word) : Prop
    extends Binary.Pushed s t j v where
  cert : CertStep s t

theorem certPutBlock {bs : Bytes} {op : X86.State σ → X86Proofs.Effect} {pre : X86.State σ → Prop}
    (h : Binary.Site c s i) (j : Nat) (w : DataWritable s x (n/8)) (v : BitVec n)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (check : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = pcAt j)
    (keep : ∀ t, (op s).Holds s t → ∀ r, gpr t r = gpr s r)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (site : SiteAt i bs.length s pre := by transport_site) :
    ∃ t, CertPut s t j x v := by
  obtain ⟨t,written⟩ := Binary.putBlock h j w v run check ok base bytes mem dest keep
  exact ⟨t,written,certRecord h run check ok base bytes written.next
    (by rw [written.rip]; exact safe) lo pin site⟩

theorem certPushReg (h : Binary.Site c s i) (room : DataWritable s (pushAddr s) 8)
    (j : Nat) (d : Reg) (len : Nat) {bs : Bytes}
    (run : StepEffect (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (exactly : StepExact (DataPushPre (pcAt i)) (codeRange (pcAt i) bs)
      (pushR64Effect (σ := σ) (pcAt i) len d))
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (dest : pcAt i + BitVec.ofNat 64 len = pcAt j)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (site : SiteAt i bs.length s (DataPushPre (pcAt i)) := by transport_site) :
    ∃ t, CertPush s t j (gpr s d) := by
  obtain ⟨t,p⟩ := h.pushReg room j d len run exactly base bytes dest
  exact ⟨t,p,certRecord h run exactly ⟨h.rip,room⟩ base bytes p.step
    (by rw [p.rip]; exact safe) lo pin site⟩

theorem certDirect [StackModel σ] (h : Binary.Site c s i) (room : DataWritable s (pushAddr s) 8)
    (dest ret : Nat) (disp : BitVec 32)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take (encodeCallRel32 disp).length = encodeCallRel32 disp)
    (target : branchTarget (pcAt i) 5 (disp.signExtend 64) = pcAt dest)
    (addr : pcAt i + 5 = pcAt ret) (limit : (pcAt dest).toNat < 0x100100000)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt dest) := by decide)
    (pin : Slice image i (encodeCallRel32 disp) := by exact sectionAt (by decide +kernel))
    (site : SiteAt i (encodeCallRel32 disp).length s (DataPushPre (pcAt i)) := by transport_site) :
    ∃ t, CertPush s t dest (pcAt ret) := by
  obtain ⟨t,p⟩ := h.direct room dest ret disp base bytes target addr limit
  have low := Nat.lt_of_lt_of_le (target.symm ▸ limit) h.wide
  exact ⟨t,p,certRecord h (call_rel32_effect_step_data (pcAt i) disp low)
    (call_rel32_effect_exact_data (pcAt i) disp low) ⟨h.rip,room⟩ base bytes p.step
    (by rw [p.rip]; exact safe) lo pin site⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine
