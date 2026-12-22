import Harness.Proofs.WorkRead.Context
import Harness.Proofs.WorkRead.Helpers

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

theorem start (trap : OpenTrap) (entry : Entry s f a) (tool : a.tool = .readFile) :
    ∃ t, Segment s t ∧ AtOpen a t := by
  have ctx : Context a s :=
    ⟨⟨f,entry.prepared⟩,entry.first,entry.low,entry.space,entry.bp⟩
  have site : Binary.Site readEntryCode s 0x1d87 :=
    ⟨entry.ready,by rw [entry.ip,tool]; rfl,wide,entry.buf.image.code ToolsElf.readEntryFound⟩
  obtain ⟨t,path,nr,addr,flags,mode,status,sp,bp⟩ := trap site
  have buf := entry.buf.same path.mem
  exact ⟨t,⟨outsideEntry.path path.route,.same sp path.mem⟩,
    openRequest path.toSite buf.image nr,
    ctx.same path.mem sp bp,buf,nr,addr,flags,mode,status⟩

theorem AtOpen.after (h : AtOpen a s) (res : Resume r k n e s t 0x1d9a) :
    Context a t ∧ PartialReply t [] ∧ Binary.Site body1d87 t 0x1d9c := by
  obtain ⟨ctx,buf⟩ := h.ctx.resume h.buf res (by
    intro j hit
    rw [destinations,h.nr] at hit
    exact False.elim hit)
  exact ⟨ctx,buf,res.ready,res.ip,wide,buf.image.code body1d87Found⟩

theorem deniedReply (err : ErrorReplies) (h : AtOpen a s) (res : Resume r k n e s t 0x1d9a)
    (neg : e.code r < 0) : Reply t := by
  obtain ⟨ctx,buf,site⟩ := h.after res
  exact err.denied ctx site buf
    ((res.kept 15 (by decide) (by decide) (by decide) (by decide)).trans h.status)
    (by rw [res.result]; exact neg)

theorem first (h : AtOpen a s) (res : Resume r k n e s t 0x1d9a)
    (fd : (r.state e.resume).cpu.GPR[0] = 2) : ∃ u, Segment t u ∧ AtRead a u := by
  obtain ⟨ctx,buf,site⟩ := h.after res
  have two : gpr t 0 = 2 := by rw [res.after.regs] at fd; exact fd
  obtain ⟨u,path,nr,file,addr,size,total,ptr,saved,bp,sp⟩ :=
    ProcessResults.firstRead site (by rw [two]; rfl)
  have out := buf.same path.mem
  exact ⟨u,⟨outsideBody.path path.route,.same sp path.mem⟩,
    readRequest path.toSite out.image nr (file.trans two) addr size,
    ctx.same path.mem sp bp,nr,file.trans two,addr,size,⟨[],out,by decide,total⟩,ptr,
    saved.trans two⟩

theorem AtRead.after (h : AtRead a s) (res : Resume r k n e s t 0x1e07) :
    Context a t ∧ Binary.Site body1d87 t 0x1e09 ∧ gpr t 14 = 2 ∧ gpr t 12 = inputArray ∧
    ∃ xs, PartialReply t xs ∧ xs.length ≤ 16320 ∧ gpr t 8 = word xs.length := by
  obtain ⟨xs,prior,limit,total⟩ := h.buf
  obtain ⟨ctx,buf⟩ := h.ctx.resume prior res (by
    intro j hit
    have := readSpan h.nr h.dest h.size j hit
    omega)
  exact ⟨ctx,⟨res.ready,res.ip,wide,buf.image.code body1d87Found⟩,
    (res.kept 14 (by decide) (by decide) (by decide) (by decide)).trans h.saved,
    (res.kept 12 (by decide) (by decide) (by decide) (by decide)).trans h.ptr,
    xs,buf,limit,(res.kept 8 (by decide) (by decide) (by decide) (by decide)).trans total⟩

theorem failed (h : AtRead a s) (res : Resume r k n e s t 0x1e07)
    (neg : e.code r < 0) : ∃ u pc, Segment t u ∧ AtClose a u pc := by
  obtain ⟨ctx,site,fd,_,xs,buf,_,_⟩ := h.after res
  have sign : (gpr t 0).msb = true := by
    have value := res.result
    cases sign : (gpr t 0).msb with
    | true => rfl
    | false => rw [BitVec.toInt_eq_toNat_of_msb sign] at value; omega
  obtain ⟨u,path,nr,file,val,sp,bp⟩ := ProcessResults.closeOnError site sign
  have out := buf.same path.mem
  exact ⟨u,0x1dc8,⟨outsideBody.path path.route,.same sp path.mem⟩,
    closeRequest path.ready path.rip (.inl rfl) out.image nr,
    ctx.same path.mem sp bp,nr,file.trans fd,xs,out,.inl ⟨rfl,by rw [val,res.result]; exact neg⟩⟩

theorem successReply (ctx : Context a t) (buf : PartialReply t xs)
    (site : Binary.Site body1e7f t 0x1eea)
    (empty : xs = [] ↔ gpr t 8 = 0) : Reply t := by
  by_cases nil : xs = []
  · have zero := empty.mp nil
    subst xs
    exact emptyReply site buf ctx.room ctx.space zero
  · have nonzero := fun eq => nil (empty.mpr eq)
    obtain ⟨u,done,flag⟩ := ProcessResults.closeBranch site
    rw [ite_eq_right nonzero] at done
    have out := buf.same done.mem
    refine ⟨u,(true,xs),outsideTail.path done.route,
      .same (by change gpr u 4 = gpr t 4; rw [flag]; rfl) done.mem,
      ⟨done.ready,done.rip,wide,out.image.code ToolsEffects.body2000Found⟩,
      .fit out (List.length_pos_iff.mpr nil),?_⟩
    rw [dword,flag]; rfl

theorem closeReply (err : ErrorReplies) (h : AtClose a s pc) (res : Resume r k n e s t pc) :
    Reply t := by
  obtain ⟨xs,prior,which⟩ := h.buf
  obtain ⟨ctx,buf⟩ := h.ctx.resume prior res (by
    intro j hit
    rw [destinations,h.nr] at hit
    exact False.elim hit)
  rcases which with ⟨rfl,neg⟩ | ⟨rfl,empty⟩
  · refine err.failed ctx ⟨res.ready,res.ip,wide,buf.image.code body1d87Found⟩ buf ?_
    rw [res.kept 13 (by decide) (by decide) (by decide) (by decide)]
    exact neg
  · refine successReply ctx buf ⟨res.ready,res.ip,wide,buf.image.code body1e7fFound⟩ ?_
    rw [res.kept 8 (by decide) (by decide) (by decide) (by decide)]
    exact empty

end JobChannel.HTTPS.Agent.WorkRead
