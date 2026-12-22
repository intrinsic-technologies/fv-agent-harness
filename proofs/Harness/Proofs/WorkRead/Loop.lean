import Harness.Proofs.WorkRead.Steps
import Harness.Proofs.WorkRead.Data

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

namespace JobChannel.HTTPS.Agent.WorkRead
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared
open ToolsEffects (body1d87 body1d87Found body1e7f body1e7fFound)
open ToolsElf (readEntryCode)

open _root_.JobChannel.Harness
open Harness.Spec.Headline
open ProcessResults (Entry Route Request Resume PartialReply StackRoom inputArray destinations
  putFootprint)
open Controller (word natWord)

variable {r : KernelRun} {k n pc : Nat} {e : ResultIO.Event} {f : Frame}
  {a : Tools.Action} {s t : CPU} {xs : Bytes}

private theorem empty_iff (limit : xs.length ≤ 16320) (total : gpr t 8 = word xs.length) :
    xs = [] ↔ gpr t 8 = 0 := by
  rw [total]
  constructor
  · intro h
    rw [h]
    rfl
  · intro eq
    have val := congrArg BitVec.toNat eq
    rw [natWord (by omega)] at val
    exact List.length_eq_zero_iff.mp val

theorem eof (ctx : Context a t) (site : Binary.Site body1d87 t 0x1e09)
    (fd : gpr t 14 = 2) (buf : PartialReply t xs)
    (limit : xs.length ≤ 16320) (total : gpr t 8 = word xs.length)
    (zero : gpr t 0 = 0) : ∃ u pc, Segment t u ∧ AtClose a u pc := by
  obtain ⟨u,⟨_,l,q⟩,path,mem,nr,file,sum,_,bp,sp⟩ :=
    ProcessResults.closeOnEof site buf.image zero
  have out := buf.same mem
  exact ⟨u,0x1ee8,⟨(outsideBody.path l).join (outsideTail.path q),.same sp mem⟩,
    closeRequest path.ready path.rip (.inr rfl) out.image nr,
    ctx.same mem sp bp,nr,file.trans fd,xs,out,.inr ⟨rfl,empty_iff limit (sum.trans total)⟩⟩

theorem positive {bs : Bytes} (ctx : Context a t) (fd : gpr t 14 = 2)
    (chunk : ProcessResults.ReadChunk t xs bs) :
    (∃ u, Segment t u ∧ AtRead a u) ∨ ∃ u pc, Segment t u ∧ AtClose a u pc := by
  obtain ⟨v,pathToStore,stored⟩ := put chunk
  by_cases fits : xs.length + bs.length ≤ 16320
  · obtain ⟨u,path,buf,nr,file,addr,len,total,source,saved,bp,sp⟩ := stored.again fits
    have delta : Changed t.external u.external (putFootprint t) := by
      rw [path.mem]; exact stored.frame
    exact .inl ⟨u,⟨pathToStore.join (outsideBody.path path.route),
      .put ctx.space sp delta⟩,
      readRequest path.toSite buf.image nr (file.trans fd) addr len,
      ctx.put delta sp bp,nr,file.trans fd,addr,len,
      ⟨xs ++ bs,buf,by rw [List.length_append]; exact fits,total⟩,source,saved.trans fd⟩
  · obtain ⟨u,pathToClose,last⟩ := mark stored chunk (Nat.lt_of_not_ge fits)
    refine .inr ⟨u,0x1ee8,⟨pathToStore.join pathToClose,
      .put ctx.space last.sp last.frame⟩,
      closeRequest last.site.ready last.site.rip (.inr rfl) last.buf.image last.nr,
      ctx.put last.frame last.sp last.bp,last.nr,last.fd.trans fd,_,last.buf,
      .inr ⟨rfl,?_⟩⟩
    constructor
    · intro nil
      have len := congrArg List.length nil
      rw [List.length_append,List.length_take,List.length_append,List.length_nil] at len
      omega
    · intro zero
      exact (last.nonzero zero).elim

theorem read (h : AtRead a s) (res : Resume r k n e s t 0x1e07)
    (file : ResultIO.FileCall r k e (.read 2 8192)) (ok : 0 ≤ e.code r) :
    (∃ u, Segment t u ∧ AtRead a u) ∨ ∃ u pc, Segment t u ∧ AtClose a u pc := by
  obtain ⟨ctx,site,fd,ptr,xs,buf,limit,total⟩ := h.after res
  have small : (gpr t 0).toNat ≤ 4096 := by
    have bound := readBound file ok
    rw [res.after.regs] at bound
    exact bound
  by_cases empty : (gpr t 0).toNat = 0
  · exact .inr (eof ctx site fd buf limit total (BitVec.eq_of_toNat_eq empty))
  obtain ⟨bs,len,data⟩ := input (s := t) buf.image small
  have count : gpr t 0 = word bs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [natWord (by omega),len]
  exact positive (xs := xs) (bs := bs) ctx fd
    ⟨site,ctx.room,buf,total,ptr,count,data,by omega,by omega,limit⟩

end JobChannel.HTTPS.Agent.WorkRead
