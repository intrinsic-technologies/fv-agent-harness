import Harness.Proofs.HighResponseBranches
import Harness.Proofs.ProcessTransportCursorLib

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open _root_.JobChannel.Harness
open Transport

theorem Transport.CertCursor.replyJoin {σ : Type} [PhysicalMemory σ] [Bindings]
    [Translate_Linear_To_Physical.Semantics σ] [Handle_Vectored_Event.Semantics σ]
    [MemoryModel σ] {s t u : X86.State σ} {c : Region} {i j : Nat}
    (p : CertCursor c s t i) (q : CertCursor c t u j) : CertCursor c s u j :=
  ⟨p.toCursor.join q.toCursor,p.cert.join q.cert⟩

namespace Decode.Checked

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u : X86.State σ} {c : Region} {i j n k : Nat} {x : Word} {bs : Bytes}

structure PutBlock (s t : X86.State σ) (j : Nat) (x : Word) {n : Nat} (v : BitVec n) : Prop
    extends Binary.PutBlock s t j x v where
  cert : CertStep s t

theorem putBlock {raw : Bytes} {op : X86.State σ → Effect} {pre : X86.State σ → Prop}
    (h : Binary.Site c s i) (j : Nat) (w : DataWritable s x (n/8)) (v : BitVec n)
    (run : StepEffect pre (codeRange (pcAt i) raw) op)
    (check : StepExact pre (codeRange (pcAt i) raw) op)
    (ok : pre s)
    (base : pcAt c.base + BitVec.ofNat 64 (i-c.base) = pcAt i)
    (bytes : (c.bytes.drop (i-c.base)).take raw.length = raw)
    (mem : (applyWrites s (op s).writes).external = memStore s.external x v)
    (dest : (op s).rip = pcAt j)
    (keep : ∀ t, (op s).Holds s t → ∀ r, gpr t r = gpr s r)
    (lo : i < 0x4c6e := by decide)
    (safe : SafeEdge i (pcAt j) := by decide)
    (pin : Slice image i raw := by exact sectionAt (by decide +kernel))
    (site : SiteAt i raw.length s pre := by transport_site) :
    ∃ t, PutBlock s t j x v := by
  obtain ⟨t,p⟩ := Binary.putBlock h j w v run check ok base bytes mem dest keep
  exact ⟨t,p,certRecord h run check ok base bytes p.next (by rw [p.rip]; exact safe) lo pin site⟩

structure InReply (s t : X86.State σ) (pc n : Nat) : Prop
    extends Decode.InReply s t pc n where
  safe : SafeReturn (stackTop s)
  cert : CertWalk s t

theorem InReply.later (p : InReply s t i n) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3) :
    InReply s u j n :=
  ⟨p.toInReply.later q.toCursor bp sp len,p.safe,p.cert.join q.cert⟩

omit [DataModel σ] in
theorem x3fa6 {origin : X86.State σ} (h : CertCursor bindingCode origin s 0x3fa6) :
    ∃ t, CertCursor bindingCode origin t 0x3fa9 ∧
      gpr t = setReg (gpr s) 15 ((dword s 15 ^^^ dword s 15).setWidth 64) := by
  obtain ⟨t,go,e⟩ := certExec h 0x3fa9
    (xor_r32_r32_rex_effect_step 0x100003fa6 0x45 0xff (by decide) (by decide))
    (xor_r32_r32_rex_effect_exact 0x100003fa6 0x45 0xff (by decide) (by decide))
    h.rip rfl rfl rfl rfl
  refine ⟨t,go,?_⟩
  refine written (t := t) (s := s) (d := 15) e.writes ?_
  intro j ne
  exact e.agrees.agree (.reg j) (by change _ ∉ [Component.reg 15,.flags,.rip]; simp; exact ne) rfl

variable [Separate σ]

theorem InReply.fieldStore {value : BitVec 32} (p : InReply s t i n)
    (w : PutBlock t u j x value)
    (loc : 0x1008a7744 ≤ x.toNat ∧ x.toNat + 4 ≤ 0x100de79a4 ∧
      (x.toNat + 4 ≤ 0x1008a7750 ∨ 0x1008a7764 ≤ x.toNat)) :
    InReply s u j n ∧ Changed t.external u.external (SpanAt x 4) ∧
      memLoad u.external x 32 = value := by
  obtain ⟨q,d,v⟩ := p.toInReply.fieldStore w.toPutBlock loc
  exact ⟨⟨q,p.safe,p.cert.join (.one w.cert)⟩,d,v⟩

theorem InReply.done [StackModel σ] (p : InReply s t 0x3fa9 bs.length)
    (size : dword t 15 = BitVec.ofNat 32 bs.length) (out : Resident t.external batchBase bs)
    (exit : HighEpilogue) :
    ∃ u, ReplyDone s u bs ∧ u.external = t.external ∧ CertWalk s u :=
  exit p.toInReply size out p.safe p.cert

theorem InReply.reject [StackModel σ] (p : InReply s t 0x3fa6 0) (exit : HighEpilogue) :
    ∃ u, ReplyDone s u [] ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x3fa6 (CertCursor.start (p.site bindingFound))
  rw [BitVec.xor_self] at ga
  have pa := p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨u,h,_,cert⟩ := pa.done (bs := []) (by rw [dword,ga]; rfl) Resident.nil exit
  exact ⟨u,h,cert⟩

end Decode.Checked
end JobChannel.HTTPS.Agent.ServiceElf
