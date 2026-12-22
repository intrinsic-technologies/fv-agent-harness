import Harness.Proofs.HighMainLimits
import Harness.Proofs.HighMainStable
import Harness.Proofs.HighAdmitSpec
import Harness.Proofs.HighMainCallsSpec

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain

open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http.Cpu Code
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {root s : Slot.CPU} {key : Option Bytes} {loop : Main.Loop} {xs : Bytes}

open Secure (globalEnd)
open JobChannel.Controller (word32)
variable {a : Slot.CPU} {v : History.State × Bytes} {wire : Bytes}

theorem checkInputs (h : Request root s key loop xs) (call : Invoke s a 0x23aa 0x4ac0 0)
    (ptr : gpr a 7 = gpr s 15) (len : gpr a 6 = (dword s 12).setWidth 64)
    (keep : Keep s a [4,7,6]) :
    HistoryCall .send root s a 0x23aa 0x4ac0 key loop.history xs := by
  have size : dword s 12 = word32 xs.length := by
    change dword s 12 = BitVec.ofNat 32 xs.length
    rw [←h.len,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [size] at len
  exact historyCall h.ctx call (by decide) keep (ptr.trans h.query) len h.range.2 h.data

theorem checkStable {b : Slot.CPU}
    (call : HistoryCall .send root s a 0x23aa 0x4ac0 key loop.history xs)
    (result : History.Machine.Body .send a b v) : Stable s b := by
  intro x range
  have stack := call.ctx.stack
  have depth := call.invoked.distance
  refine Eq.trans (result.delta.keep x ?_) (call.invoked.delta.other x (.inl (by omega)))
  intro hit
  have := History.Machine.Footprint.disjoint call.args.depth hit
  omega

theorem chargeCheck (req : Request root s key loop xs)
    (valid : key.isSome = true) (h : HistoryBack .send root s a 0x4ac0 key v) :
    ∃ t, ProtectedWalk a t ∧ Stable a t ∧
      if v.2 ≠ [] ∧ v.2.length ≤ loop.remaining then
        Provider root t key (loop.booked v.1 v.2) v.2
      else Code.Rejected root t key := by
  have locals := req.locals.move req.ctx (h.kept _ (by decide)) h.above
  have lim := locals.bound.budget
  obtain ⟨t,pt,size,keep⟩ := creditPath h.here
    (h.ctx.localPerm (n := 52) (len := 4) (by decide)).1 (by rw [locals.credit]; exact lim)
  have ctx := h.ctx.kept pt.forget keep (by decide) (by decide)
  have status := (keep 13 (by decide)).trans ((h.kept 13 (by decide)).trans req.status)
  have stored := locals.move h.ctx (keep _ (by decide))
    (t := t) (fun _ _ => by rw [pt.mem])
  have length := (congrArg BitVec.toNat size).trans h.len
  simp only [h.len,locals.credit,List.length_pos_iff] at pt
  refine ⟨t,pt.safe,.ofMem pt.mem,?_⟩
  split
  · rename_i ok
    rw [ite_eq_left ok] at pt
    refine ⟨ctx,⟨?_,?_,stored.time,?_,?_,stored.unavailable,
      (keep _ (by decide)).trans ((h.kept _ (by decide)).trans req.query),
      (keep.dword _ (by decide)).trans ((h.kept.d _ (by decide)).trans req.cap),
      status⟩,pt.toAt,valid,?_,length,⟨List.length_pos_iff.mpr ok.1,h.bound⟩,?_⟩
    · rw [length,stored.credit]; exact Nat.sub_add_cancel ok.2
    · rw [stored.credit]; exact lim
    · rw [stored.turn]; rfl
    · have used := stored.bound.turns
      have pos := List.length_pos_iff.mpr ok.1
      simp only [Main.Loop.booked]
      omega
    · exact (keep _ (by decide)).trans (h.ptr.trans (ite_eq_right ok.1))
    · rw [pt.mem]; exact h.data
  · rename_i bad
    rw [ite_eq_right bad] at pt
    exact ⟨_,ctx,pt.toAt,status⟩

theorem providerFrame (h : Provider root s key loop wire) : Saved s 0x4ad1 7 [] := by
  have area := h.ctx.area
  have stack := h.ctx.stack
  exact ⟨h.here.mapped,h.here.wide,h.here.ready,h.here.ip,
    area.lower (by decide) (by omega) (by omega),True.intro⟩

theorem providerPosting (h : Provider root s key loop wire) (supply : Supplies root)
    (call : Invoke s a 0x1a82 0x4aed 6)
    (accessEq : gpr a 7 = Code.access) (wireEq : gpr a 6 = gpr s 0)
    (length : gpr a 2 = (dword s 12).setWidth 64)
    (ptr : gpr a 3 = 0x100fe7db0) (output : gpr a 1 = 0x100fe7db0)
    (keep : Keep s a [4,7,6,2,3,1]) : Stable s a ∧ Posting root s a key loop wire := by
  have area := h.ctx.area
  have stack := h.ctx.stack
  have dist := call.distance
  have high : globalEnd ≤ (stackPtr a).toNat := by change 0x103ef1000 ≤ _; omega
  have small := Nat.le_of_lt (stackPtr a).isLt
  have active : key = some (key.getD []) := by
    have := h.valid
    cases key <;> simp_all only [Option.isSome_none,Bool.false_eq_true,Option.getD_some]
  have live := h.ctx.keyHeld
  rw [active] at live
  have st := h.ctx.staticData
  have start := (st.startAccess supply live).move call.delta high
  have data := (st.keyAt supply live).move call.delta (Nat.le_trans (by decide) high) small
  have raw := h.body.move call.delta high small
  rw [←wireEq] at raw
  have endOk : (pcAt 0x4aed).toNat < memoryLimit Slot.Mem :=
    Nat.lt_of_lt_of_le (by decide : (pcAt 0x4aed).toNat < 0x100100000) h.here.wide
  have later := st.move call.delta (Nat.le_trans (by decide) high)
  have ready := postReady call.frame endOk (by decide) (by omega) (by omega)
    (area.move call.delta) (supply.tls.next later.change) (supply.input.move later.change)
    start (later.parser supply) data raw accessEq output
    (by rw [dword,length,BitVec.setWidth_setWidth_of_le _ (by decide),
      BitVec.setWidth_eq,h.length])
  exact ⟨.above call.delta (by omega),h,call,ptr,keep,ready,later.arena supply.arena⟩

theorem requestPost (calls : Calls) (admission : AdmitWalk) : RequestPost := by
  intro root s key loop xs supply req pc valid
  obtain ⟨a,enter,inv,ptr,len,keep⟩ := calls.checkCall (n := 0) (req.ctx.base.saved pc (by decide))
  have call := checkInputs req inv ptr len keep
  obtain ⟨b,result,body⟩ := admission (call.site History.Machine.Admission.found)
    call.args call.invoked.frame.bank.top
  obtain ⟨t,back,kept,choice⟩ := chargeCheck req valid (call.returned result)
  have earlier := (enter.join body).join back.walk
  have same := (checkStable (loop := loop) call result).trans kept
  split at choice
  · rename_i ok
    obtain ⟨u,last,invoke,acc,data,size,raw,out,regs⟩ := calls.postCall (providerFrame choice)
    obtain ⟨more,posted⟩ := providerPosting choice supply invoke acc data size raw out regs
    refine ⟨u,earlier.join last,same.trans more,?_⟩
    simp only [ite_eq_left ok]
    exact ⟨t,posted⟩
  · rename_i bad
    refine ⟨t,earlier,same,?_⟩
    simp only [ite_eq_right bad]
    exact choice

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighMain
