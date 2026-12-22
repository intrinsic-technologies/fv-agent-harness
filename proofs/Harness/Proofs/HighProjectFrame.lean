import Harness.Proofs.HighResponseFrame
import Harness.Proofs.HighResponseScope
import Harness.Proofs.ServiceObservableLibLength

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open Transport (CertCursor CertStep CertWalk SafeReturn certStrlenRet)
open ToolsArgs (libSpill)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u : X86.State σ} {j pc : Nat} {x : Word} {bs : Bytes}

theorem Invoke.certStrlen [Separate σ] [StackModel σ] (w : Invoke t u 0xc8 j)
    (call : CertStep t u) (input : CText t.external (gpr t 7) bs)
    (safe : SafeReturn (pcAt j) := by decide) :
    ∃ v, After t v j (BitVec.ofNat 64 bs.length) ∧
      Changed t.external v.external (Spills t 2) ∧ CertWalk t v := by
  have := w.depth
  have := w.spNat
  have := w.args.room.2
  have room : Room u := by unfold Room; omega
  have := room.push
  have d : Changed t.external (libSpill u) (Spills t 2) :=
    (w.diff.widen (by unfold Spills; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt Spills; intros; omega))
  have layout := libLayout room w.args.loaded w.args.target Ulib.strlenFound
  have src : ∀ t' : X86.State σ, t'.external = libSpill u → ToolsArgs.CStringAt t' (gpr u 7) bs := by
    have := input.lo
    have := input.hi
    intro t' mem
    have live : Loaded t'.external := mem.symm ▸ (spill room).live w.args.loaded
    rw [w.keep 7 (by decide)]
    exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (by unfold Spills; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega))
      (.inr (.inr (.inl (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)))),input.clean⟩
  have addr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  obtain ⟨v,ret,walk⟩ := certStrlenRet (w.site Ulib.strlenFound) layout src
    (by rw [addr]; exact safe)
  exact ⟨v,w.back ⟨ret.path.path,ret.rip,ret.ready,ret.sp,rfl,ret.saved,ret.value⟩,
    ret.mem.symm ▸ d,.cons call (Transport.DecoderScope.ofLow ret.path walk)⟩

namespace Checked

open Projection (LocalStep)
variable {tab : Table} {items : List Item} {seen : List Bytes}
  {c : Region} {n : Nat} {P : Nat → Prop}

theorem InReply.localPut [Separate σ] {val : BitVec n} (p : InReply s t pc 0) (k : Nat)
    (w : PutBlock t u j x val) (loc : x = frameAt s k) (lo : 40+n/8 ≤ k) (hi : k ≤ 480)
    (size : n ≤ 64) (whole : n%8 = 0) :
    InReply s u j 0 ∧ Changed t.external u.external (SpanAt (frameAt s k) (n/8)) ∧
      memLoad u.external (frameAt s k) n = val := by
  obtain ⟨q,ch,value⟩ := p.toInReply.localPut k w.toPutBlock loc lo hi size whole
  exact ⟨⟨q,p.safe,p.cert.join (.one w.cert)⟩,ch,value⟩

def Reject (s : X86.State σ) : Prop := ∃ u, ReplyDone s u [] ∧ CertWalk s u

theorem rejectProjection [Separate σ] [StackModel σ] (exit : HighEpilogue)
    (p : InReply s t 0x3fa9 0) (zero : dword t 15 = 0) : Reject s := by
  obtain ⟨u,h,_,walk⟩ := InReply.done (bs := []) p zero (by intro i hi; cases hi) exit
  exact ⟨u,h,walk⟩

structure At (s t : X86.State σ) (pc : Nat) (tab : Table) (seen : List Bytes)
    (items : List Item) : Prop extends toChecked : InReply s t pc 0 where
  rows : gpr t 12 = values
  zero : dword t 15 = 0
  table : Contains t.external tab
  names : Seen t.external seen
  batch : Batch s t.external items
  ro : Constants s.external

theorem At.wrap (p : Projection.At s t pc tab seen items)
    (safe : SafeReturn (stackTop s)) (cert : CertWalk s t) : At s t pc tab seen items :=
  ⟨⟨p.toInReply,safe,cert⟩,p.rows,p.zero,p.table,p.names,p.batch,p.ro⟩

theorem At.forget (p : At s t pc tab seen items) : Projection.At s t pc tab seen items :=
  ⟨p.toChecked.toInReply,p.rows,p.zero,p.table,p.names,p.batch,p.ro⟩

theorem At.later (p : At s t pc tab seen items) (q : CertCursor c t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (len : gpr u 3 = gpr t 3)
    (rows : gpr u 12 = gpr t 12) (zero : gpr u 15 = gpr t 15) : At s u j tab seen items :=
  At.wrap (p.forget.later q.toCursor bp sp len rows zero) p.safe (p.cert.join q.cert)

theorem At.store {val : BitVec n} (p : At s t pc tab seen items) (q : InReply s u j 0)
    (w : PutBlock t u j x val) (ch : Changed t.external u.external P)
    (loc : ∀ j, P j → LocalStep s j) : At s u j tab seen items :=
  At.wrap (p.forget.store q.toInReply w.toPutBlock ch loc) q.safe q.cert

end Checked
end JobChannel.HTTPS.Agent.ServiceElf.Decode
