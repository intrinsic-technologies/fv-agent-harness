import Harness.Proofs.ProcessTransportBufferGuestSpec
import Harness.Proofs.ProcessTransportCursorLib
import Harness.Proofs.HighMainCertPath
import Harness.Proofs.ProcessScrubCleanWalk
import Harness.Proofs.ProcessScrubWrite

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Transport

attribute [local instance] SiteScope.noFill

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t origin : X86.State σ} {i j : Nat} {ra : Word} {c : Region}

abbrev Ordinary (ra : Word) : Prop :=
  ra ≠ pcAt 0x49b8 ∧ ra ≠ pcAt 0x1a82 ∧ ra ≠ pcAt 0x18cc

theorem arrive (step : CertStep s t) (keep : ProtectedWrite s t)
    (rip : t.RIP = ra) (target : Ordinary ra := by decide) : ProtectedWalk s t := by
  refine .one step keep ?_
  unfold ProtectedTarget
  rw [rip]
  exact ⟨target.1,target.2.1,fun e => (target.2.2 e).elim⟩

theorem readOnly (step : CertStep s t) (mem : t.external = s.external)
    (rip : t.RIP = ra) (target : Ordinary ra := by decide) : ProtectedWalk s t :=
  arrive step (.still mem) rip target

structure LocalCursor (c : Region) (origin s : X86.State σ) (i : Nat) : Prop
    extends Binary.Cursor c origin s i where
  safe : ProtectedWalk origin s

theorem LocalCursor.start (h : Binary.Site c s i) : LocalCursor c s s i := ⟨h.start,.nil _⟩

theorem localExec {bs : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : LocalCursor c origin s i) (j : Nat)
    (run : StepEffect pre (codeRange (pcAt i) bs) op)
    (exactly : StepExact pre (codeRange (pcAt i) bs) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take bs.length = bs)
    (mem : (applyWrites s (op s).writes).external = s.external)
    (dest : (op s).rip = pcAt j)
    (range : (pcAt c.base).toNat ≤ (pcAt i).toNat ∧
      (pcAt i).toNat < (pcAt c.base).toNat + c.bytes.length := by decide)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by first | decide | split <;> decide)
    (pin : Slice image i bs := by exact sectionAt (by decide +kernel))
    (site : SiteAt i bs.length s pre := by transport_site)
    (ordinary : ProtectedOffset j := by first | decide | split <;> decide) :
    ∃ t, LocalCursor c origin t j ∧ (op s).Holds s t := by
  have code := h.toSite.part _ base bytes
  obtain ⟨t,step,r,e⟩ := run s h.ready code ok
  have eq := (exactly s h.ready code ok t step).trans mem
  have edge := certRecord h.toSite run exactly ok base bytes step
    (by rw [e.rip,dest]; exact safe) lo pin site
  exact ⟨t,⟨⟨⟨r,e.rip.trans dest,h.wide,CodeIn.of_external_eq eq h.text⟩,
    h.route.join (.cons (by rw [Member,h.rip]; exact range) step (.nil _)),eq.trans h.mem⟩,
    h.safe.join (readOnly edge eq (e.rip.trans dest) ordinary)⟩,e⟩

end JobChannel.HTTPS.Agent.ServiceElf.Buffer.Certified
