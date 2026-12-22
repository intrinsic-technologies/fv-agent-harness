import Harness.Proofs.ServiceMainTime
import Harness.Proofs.ServiceHistoryBraces
import Harness.Proofs.ServiceHistoryDeliverySites

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd srcAddr dstEnd dstAddr textEnd)
open _root_.JobChannel.Harness
variable [DataModel σ] {root a b : X86.State σ} {key : Option Bytes}
  {loop : Main.Loop} {book : History.State} {bs xs : Bytes} {env : Secure.Environment σ}
  {n d len : Nat}
open History.Machine (Routine Space Footprint)
open JobChannel.Controller (word word32)
variable {r : Routine} {ip ret : Nat} {v : History.State × Bytes}

structure HistoryCall (r : Routine) (root s a : X86.State σ) (ip ret : Nat)
    (key : Option Bytes) (book : History.State) (xs : Bytes) : Prop where
  ctx : Context root s key book
  invoked : Invoke s a ip ret 0
  keep : Keep s a [4,7,6]
  args : History.Machine.Entry r a book xs
  sentinel : memLoad a.external 0x1008a7750 32 = 0

theorem historyCall (ctx : Context root s key book) (call : Invoke s a ip ret 0)
    (small : (pcAt ret).toNat < 0x100100000) (keep : Keep s a [4,7,6])
    (ptr : gpr a 7 = r.input) (len : gpr a 6 = (word32 xs.length).setWidth 64)
    (bound : xs.length ≤ r.capacity) (data : Resident s.external r.input xs) :
    HistoryCall r root s a ip ret key book xs := by
  have stack := ctx.stack
  have sp := call.distance
  have state := ctx.history.move call.delta call.frame.mapped (by omega)
  have target : (stackTop a).toNat < memoryLimit σ := by
    rw [call.frame.bank.top]; exact Nat.lt_of_lt_of_le small call.frame.wide
  have fit : xs.length ≤ 0x400000 := Nat.le_trans bound (by cases r <;> decide)
  refine ⟨ctx,call,keep,⟨⟨by unfold Space; omega,state.layout,target⟩,?_,
    state.constants,state.tools,state.rep,ptr,?_,by omega,?_⟩,state.sentinel⟩
  · have limit : r.depth ≤ 2304 := by cases r <;> decide
    unfold Space; omega
  · rw [dword,len,BitVec.setWidth_setWidth_of_le _ (by decide),BitVec.setWidth_eq]
  · intro _
    have hi : r.input.toNat + xs.length ≤ 0x1013e7db0 :=
      Nat.le_trans (Nat.add_le_add_left bound _) (by cases r <;> decide)
    exact call.delta.resident data (by omega) (by omega)

theorem HistoryCall.site {code : Region} (h : HistoryCall r root s a ip ret key book xs)
    (found : code.found ServiceElf.image) : Binary.Site code a ip :=
  ⟨h.invoked.frame.ready,h.invoked.frame.rip,h.invoked.frame.wide,
    h.args.start.layout.code found⟩

structure HistoryBack (r : Routine) (root s t : X86.State σ) (ret : Nat)
    (key : Option Bytes) (v : History.State × Bytes) : Prop where
  path : Walk s t
  ctx : Context root t key v.1
  here : At t ret
  ptr : gpr t 0 = r.pointer v.2
  len : (dword t 2).toNat = v.2.length
  bound : v.2.length ≤ r.outCap
  data : Resident t.external r.output v.2
  kept : Kept s t
  sp : stackPtr t = stackPtr s
  above : Above s t

theorem HistoryCall.returned (h : HistoryCall r root s a ip ret key book xs)
    (out : History.Machine.Body r a t v) : HistoryBack r root s t ret key v := by
  have before := h.invoked.distance
  have high := h.ctx.stack
  have low : 0x100166694 ≤ (stackPtr a).toNat := by omega
  have saved : Kept s t := by
    intro i ok
    have outside : i ∉ [4,7,6] := by
      simp only [preserved,List.mem_cons,List.not_mem_nil,or_false] at ok
      rcases ok with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (out.back.saved i ok).trans (h.keep i outside)
  have sp := out.back.sp.trans h.invoked.sp
  have ch : Binary.Change a t 0x100166694 (stackPtr a).toNat := by
    refine ⟨out.delta.rights,?_⟩
    intro x apart
    apply out.delta.keep
    intro f
    have := Footprint.disjoint h.args.depth f
    omega
  have all := (h.invoked.delta.expand low (Nat.le_refl _)).then
    (ch.expand (Nat.le_refl _) (by omega))
  have above := Above.ofChange all (Nat.le_refl _)
  have privateData : PreservesPrivate s t := by
    have u := preserve h.invoked.delta (.inr (by change 0x100de7db0 ≤ _; omega))
      (.inr (by change 0x103ef1000 ≤ _; omega))
    apply u.then
    intro x mem
    exact out.privateData h.args.depth x (Or.symm mem)
  have history : Data t v.1 := ⟨out.delta.live h.args.start.layout,out.ro h.args,
    out.tools h.args,out.rep,out.sentinel h.sentinel⟩
  have base := h.ctx.base.move all (by rw [←h.ctx.base.dist]; omega) sp (saved _ (by decide))
  refine ⟨h.invoked.walk.join out.back.path,⟨base,by rw [sp]; exact high,
      h.ctx.staticData.move all (by decide),h.ctx.erase.move all,h.ctx.keyHeld.move privateData,history,h.ctx.cold⟩,
    ⟨history.layout.text t rfl,out.back.ready,h.invoked.frame.wide,
      out.back.rip.trans h.invoked.frame.bank.top⟩,
    out.back.value,?_,out.size,out.data,saved,sp,above⟩
  have bound := out.size
  have limit : r.outCap ≤ 0x400000 := by cases r <;> decide
  rw [dword,out.back.size,word,BitVec.toNat_setWidth,BitVec.toNat_ofNat]; omega

end JobChannel.HTTPS.Agent.ServiceElf.Code
