import Harness.Proofs.ProcessResultsStores

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsElf (outputCode outputFound headerAddr)
open Controller (word word32 natWord natWord32 octet_wide)
variable {s t u origin : CPU} {addr : Word} {bs xs : Bytes} {pc : Nat}

open ToolsElf (HeaderSpace)
open _root_.JobChannel.Harness (Frame)

variable {n : Nat} {f : Frame}

theorem headerSpace (mem : Loaded s.external) (site : Binary.Site ToolsElf.outputCode s 0x1eb)
    (stack : 0x103ef0000 ≤ (headerAddr s).toNat ∧ (headerAddr s).toNat + 5 ≤ 0x103ff0000)
    (length : Resident s.external 0x10000c008 (le32 n)) (fits : n < 2^32) : HeaderSpace s n := by
  have buf : Area 0x10000c008 4 := by unfold Area; decide
  refine ⟨site,mem.text s rfl,
    ⟨by unfold endText; omega,by omega,?_⟩,by omega,mem.read buf,length,fits⟩
  intro i lt
  refine mem.write (Or.inr ?_)
  rw [bump_nat _ _ (by omega)]
  omega

theorem changedBy {x : Word} (delta : Binary.Change s t x.toNat (x.toNat+n))
    (lo : 0x103ef0000 ≤ x.toNat) : Changed s.external t.external (SpanAt x n) := by
  refine Changed.of_span (fun y off => delta.other y (by unfold SpanAt at off; omega))
    (by omega) ?_
  intro live v k ok
  exact (delta.read (live.read ok)).mem

structure Validated (s : CPU) (f : Frame) : Prop where
  site : Binary.Site outputCode s 0x1eb
  stack : 0x103ef0000 ≤ (headerAddr s).toNat ∧ (headerAddr s).toNat + 5 ≤ 0x103ff0000
  buf : ReplyBuffer s f.body
  tag : ToolsElf.resultTag (dword s 0 != 0) = f.tag
  limit : gpr s 13 = 4096

structure HeaderTrap (s : CPU) (f : Frame) : Prop where
  issue : Issuing s 0x25d (headerAddr s) 5
  offset : gpr s 8 = 0
  stack : 0x103ef0000 ≤ (headerAddr s).toNat ∧ (headerAddr s).toNat + 5 ≤ 0x103ff0000
  data : Resident s.external (headerAddr s) f.header
  buf : ReplyBuffer s f.body

theorem Validated.encode (h : Validated s f) :
    ∃ t, ToolsTrace.LocalPath outputCode s t ∧ HeaderTrap t f ∧
      Changed s.external t.external (SpanAt (headerAddr s) 5) ∧
      gpr t 4 = gpr s 4 ∧ gpr t 14 = gpr s 14 ∧ headerAddr t = headerAddr s ∧
      gpr t 12 = gpr s 12 := by
  have lo := h.stack.1
  have fits : f.body.length < 2^32 := Nat.lt_of_le_of_lt h.buf.bound (by decide)
  have room := headerSpace h.buf.image h.site h.stack h.buf.size fits
  obtain ⟨a,route,site,data,delta,bp,cap,sp,flag,args⟩ := buildHeaderFrame room
  have change := changedBy delta (by omega)
  have bufA : ReplyBuffer a f.body := h.buf.move change (by
    intro i hit
    exact Nat.le_trans lo hit.1)
  have addr : headerAddr a = headerAddr s := by rw [headerAddr,bp]; rfl
  obtain ⟨t,write,iss,mem,zero,eq,sp',flag',args'⟩ := beginWrite site (cap.trans h.limit)
  have same := eq.trans addr
  refine ⟨t,route.join write,⟨by rw [eq]; exact iss,zero,by rw [same]; exact h.stack,
    ?_,bufA.same mem⟩,?_,sp'.trans sp,flag'.trans flag,same,args'.trans args⟩
  · rw [same,mem,Frame.header,← h.tag]
    exact data
  · rw [mem]
    exact change

end JobChannel.HTTPS.Agent.ProcessResults
