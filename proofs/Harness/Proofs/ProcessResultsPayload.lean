import Harness.Proofs.ProcessResultsResume
import Harness.Proofs.ProcessResultsStep
import Harness.Proofs.ProcessResultsEmit

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace JobChannel.HTTPS.Agent.ProcessResults
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
open ToolsShared Harness.Spec.Runtime
open ToolsElf (outputCode)
open Controller (word word32)

variable {r : KernelRun} {k j l off : Nat} {s t : CPU} {addr : Word} {xs pre : Bytes}

structure Saved (s t : CPU) : Prop where
  sp : gpr t 4 = gpr s 4
  bp : gpr t 5 = gpr s 5
  cap : gpr t 13 = gpr s 13
  args : gpr t 12 = gpr s 12
  mem : t.external = s.external

structure Payload (s : CPU) (xs : Bytes) (off : Nat) : Prop where
  buf : ReplyBuffer s xs
  lt : off < xs.length
  req : Issuing s 0x2c4 (bump replyBufferAddr off) (xs.length-off)
  index : dword s 9 = word32 off
  address : gpr s 10 = replyBufferAddr
  total : dword s 8 = word32 xs.length

theorem first_payload (h : Issuing s 0x25d addr 5) (zero : gpr s 8 = 0)
    (buf : ReplyBuffer s xs) (back : Returned s t 0x25d) (ok : gpr t 0 = 5) :
    ∃ u, ToolsTrace.LocalPath outputCode t u ∧ Payload u xs 0 ∧ Saved s u := by
  have same := back.kept
  have count : gpr t 2 = 5 :=
    (same 2 (by decide) (by decide) (by decide) (by decide)).trans h.call.length
  have idx := (same 8 (by decide) (by decide) (by decide) (by decide)).trans zero
  have cap := (same 13 (by decide) (by decide) (by decide) (by decide)).trans h.limit
  obtain ⟨b,path,site,mem,limit,sp,bp,args⟩ := headerSent back.site ok count idx
  have bufB : ReplyBuffer b xs := buf.same (mem.trans back.same)
  obtain ⟨u,body,req,data,off,ptr,total,sp',bp',args'⟩ := beginBody site (limit.trans cap) bufB
  have memory := data.trans (mem.trans back.same)
  refine ⟨u,path.join body,⟨buf.same memory,buf.pos,?_,?_,ptr,total⟩,?_,?_,?_,?_,memory⟩
  · rw [bump_zero,Nat.sub_zero]; exact req
  · rw [dword,off]; rfl
  · exact sp'.trans (sp.trans (same 4 (by decide) (by decide) (by decide) (by decide)))
  · exact bp'.trans (bp.trans (same 5 (by decide) (by decide) (by decide) (by decide)))
  · exact req.limit.trans h.limit.symm
  · exact args'.trans (args.trans (same 12 (by decide) (by decide) (by decide) (by decide)))

def nextOffset (xs : Bytes) (off : Nat) := off + min (xs.length-off) 4096

def BodyAt (r : KernelRun) (k j : Nat) (pre xs : Bytes) (off : Nat) : Prop :=
  Pipes.sent r k (j-k) .result = pre ++ xs.take off

theorem BodyAt.advance (sent : BodyAt r k j pre xs off) (lt : off < xs.length)
    (more : Pipes.sent r k (l-k) .result =
      Pipes.sent r k (j-k) .result ++ (xs.drop off).take 4096) :
    BodyAt r k l pre xs (nextOffset xs off) := by
  have size : (xs.take off ++ (xs.drop off).take 4096).length = nextOffset xs off := by
    rw [List.length_append,List.length_take,List.length_take,List.length_drop,nextOffset]
    omega
  have eq : xs.take off ++ (xs.drop off).take 4096 ++ (xs.drop off).drop 4096 = xs := by
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  have taken : xs.take (nextOffset xs off) = xs.take off ++ (xs.drop off).take 4096 := by
    have te := congrArg (List.take (nextOffset xs off)) eq
    rw [← size,List.take_left] at te
    rw [← size]
    exact te.symm
  unfold BodyAt at sent ⊢
  rw [more,sent,List.append_assoc,taken]

def BodyDone (s : CPU) (xs : Bytes) : Prop :=
  Binary.Site outputCode s 0x2e4 ∧ dword s 9 = word32 xs.length ∧ dword s 8 = word32 xs.length

theorem Payload.advance (h : Payload s xs off) (back : Returned s t 0x2c4)
    (ok : gpr t 0 = word (min (xs.length-off) 4096)) :
    ∃ u, ToolsTrace.LocalPath outputCode t u ∧ Saved s u ∧
      ((nextOffset xs off = xs.length ∧ BodyDone u xs) ∨
        Payload u xs (nextOffset xs off)) := by
  have same := back.kept
  have count := (same 2 (by decide) (by decide) (by decide) (by decide)).trans h.req.call.length
  have index : dword t 9 = word32 off := by
    rw [dword,same 9 (by decide) (by decide) (by decide) (by decide)]; exact h.index
  have lt := h.lt
  obtain ⟨a,pa,delta,size,base,limit,sp,bp,args⟩ :=
    bodySent back.site ok count index (by omega) (by omega)
  have total : dword a 8 = word32 xs.length := by
    rw [size,dword,same 8 (by decide) (by decide) (by decide) (by decide)]; exact h.total
  have addr := base.trans ((same 10 (by decide) (by decide) (by decide) (by decide)).trans h.address)
  have cap := limit.trans (same 13 (by decide) (by decide) (by decide) (by decide))
  have spA := sp.trans (same 4 (by decide) (by decide) (by decide) (by decide))
  have bpA := bp.trans (same 5 (by decide) (by decide) (by decide) (by decide))
  have argsA := args.trans (same 12 (by decide) (by decide) (by decide) (by decide))
  have memA := pa.mem.trans back.same
  change dword a 0 = word32 (nextOffset xs off) at delta
  by_cases done : nextOffset xs off = xs.length
  · rw [done] at delta
    obtain ⟨u,pu,_,len,idx,_,cap',sp',bp',args'⟩ := remaining pa.toSite delta total (Nat.le_refl _) h.buf.bound
    rw [ite_eq_left (Nat.le_refl _)] at pu
    exact ⟨u,pa.route.join pu.route,⟨sp'.trans spA,bp'.trans bpA,cap'.trans cap,args'.trans argsA,pu.mem.trans memA⟩,
      .inl ⟨done,pu.toSite,idx,len⟩⟩
  have more : nextOffset xs off < xs.length := by unfold nextOffset at *; omega
  obtain ⟨u,pu,req,mem,idx,ptr,len,sp',bp',args'⟩ := nextBody pa.toSite delta total more
    h.buf.bound addr (cap.trans h.req.limit)
  exact ⟨u,pa.route.join pu,⟨sp'.trans spA,bp'.trans bpA,req.limit.trans h.req.limit.symm,args'.trans argsA,
    mem.trans memA⟩,.inr ⟨h.buf.same (mem.trans memA),more,req,idx,ptr,len⟩⟩

end JobChannel.HTTPS.Agent.ProcessResults
