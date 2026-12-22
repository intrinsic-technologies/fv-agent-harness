import Kernel.Proofs.ScheduleRunRetryStack

namespace Kernel.Proofs.Direct.SlotModel.Schedule
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Proofs.Direct.Schedule
open Kernel.Proofs.Direct.ProcessRun (fieldAddr)
open Kernel.Proofs.Direct.SlotModel.SysTransition (slotNum RetryStack RetrySaves Retry)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {x y z : View} {idle flag : Bool} {first n : Nat} {ret : Addr}
  {m : Ram} {v : Fin 16}

structure RetryFrame (idle : Bool) (first n : Nat) (ret : Addr) (x : View) : Prop where
  stack : ScanWords idle first ret x.ram
  ptr : memLoad x.ram (spill idle) 64 = fieldAddr (roundSlot first n) 688
  bp : x.regs[5] = scanBP idle
  count : x.regs[12] = bump n
  idx : x.regs[13] = slotNum (roundSlot first n)
  off : x.regs[14] = stride (roundSlot first n)

theorem RetryFrame.after (h : RetryFrame idle first n ret x)
    (fr : Frame (RetryStack (retrySp idle)) x.ram y.ram)
    (keep : ∀ j : Nat, ∀ hj : j < 32, j ∈ [5,12,13,14] → y.regs[j] = x.regs[j]) :
    RetryFrame idle first n ret y := by
  have rd : Inside (RetryStack (retrySp idle)) (spill idle) 8 := by
    apply retry_word <;> cases idle <;> decide
  exact ⟨h.stack.afterRetry fr,(fr.load (n := 64) rd).trans h.ptr,
    (keep 5 (by decide) (by decide)).trans h.bp,
    (keep 12 (by decide) (by decide)).trans h.count,
    (keep 13 (by decide) (by decide)).trans h.idx,
    (keep 14 (by decide) (by decide)).trans h.off⟩

theorem RetryFrame.matched (h : RetryFrame idle first n ret x) (mt : Matches x y) :
    RetryFrame idle first n ret y :=
  h.after (mt.mem.mono fun _ hp => RetryStack.input (retrySp.choice idle) hp)
    (fun _ _ _ => by rw [mt.regs])

structure RetryDecision (idle : Bool) (first n : Nat) (ret : Addr) (flag : Bool)
    (x : View) : Prop extends RetryFrame idle first n ret x where
  pc : x.pc = if flag then 0x208572 else 0x20857e
  top : x.regs[4] = scanTop idle
  bit : x.regs[15].setWidth 8 = setccSpec flag

theorem RetryDecision.matched (h : RetryDecision idle first n ret flag x) (mt : Matches x y) :
    RetryDecision idle first n ret flag y :=
  ⟨h.toRetryFrame.matched mt,mt.pc.trans h.pc,by rw [mt.regs,h.top],by rw [mt.regs,h.bit]⟩

theorem RetryDecision.direct (h : RetryDecision idle first n ret false x) :
    Retry (roundSlot first n) (retrySp idle) x :=
  ⟨h.pc,h.off,retrySp.choice idle,h.top.trans (retrySp.top idle)⟩

theorem retry_decide (h : RetryAt first n (scanBP idle) x)
    (sp : x.regs[4] = scanTop idle) (s : ScanWords idle first ret x.ram) :
    Registry.PC.Journal.Cert 8 x (fun z =>
      RetryDecision idle first n ret (switchRetry x.ram (roundSlot first n)) z ∧
      Frame (RetryOutside idle) x.ram z.ram) := by
  refine Registry.PC.Journal.Cert.bind (m := 7) (retry_spill h) ?_
  rintro y ⟨pc,regs,mem⟩
  have idx : y.regs[13] = slotNum (roundSlot first n) := by rw [regs,h.idx]
  have fr : Frame (RetryOutside idle) x.ram y.ram := by rw [mem]; exact retry_spill_frame _ _ _
  have cur : current y.ram = current x.ram := fr.load (n := 32) (RetryOutside.current idle)
  have eq : switchRetry y.ram (roundSlot first n) = switchRetry x.ram (roundSlot first n) :=
    by rw [switchRetry,switchRetry,cur]
  apply Registry.PC.Journal.Cert.weaken (retry_branch pc idx)
  intro z out
  have old := out.keep
  rw [regs] at old
  refine ⟨⟨⟨?_,?_,(old 5 (by decide) (by decide)).trans h.bpAt,
    (old 12 (by decide) (by decide)).trans h.count,(old 13 (by decide) (by decide)).trans h.idx,
    (old 14 (by decide) (by decide)).trans h.off⟩,by rw [out.pc,eq],
    (old 4 (by decide) (by decide)).trans sp,by rw [out.flag,eq]⟩,by rw [out.ram]; exact fr⟩
  · rw [out.ram,mem]
    exact s.spill _
  rw [out.ram,mem]
  exact word64_at _ _ _

end Kernel.Proofs.Direct.SlotModel.Schedule
