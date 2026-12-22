import Kernel.Proofs.AssemblyLeafRule
import Kernel.Proofs.SysCallTxCompleteRun
import Kernel.Proofs.NetRunPhase
import Kernel.Proofs.SysCallTxCompleteAvoidCompletion
import Kernel.Proofs.SysCallTxCompleteProbe

namespace Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.NetRun.DenialVisit (Widen PassiveBytes)
open Kernel.Proofs.Registry.PC.Avoid (OtherCert followOther)
open X86.Helpers
open Kernel.Proofs.Direct.LoaderBoundary (AvoidCert Avoids)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Kernel.Proofs.Direct.NicAdmin.Probe (Budget count)
open Kernel.Proofs.Direct.NanoTime (Caller CallPost boot mhz)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k n : Nat}
  {b : PlatformState} {pc : Addr} {op : Form} {Q : View → Prop} {q : Addr}

theorem TxP.input (h : Widen TxComplete.TxP q) : Inputs q :=
  Kernel.Proofs.Direct.NetRun.DenialVisit.Widen.input (fun _ hp => TxComplete.TxP.input hp) q h

theorem TxP.scratch (h : Widen TxComplete.TxP q) : ¬ Window 0x123fec8 0x50 q := by
  rcases h with h | h
  · exact TxComplete.TxP.scratch h
  · have := h.bounds
    unfold Window
    omega

theorem TxP.head (h : Widen TxComplete.TxP q) : ¬ Window 0x62a9e4 2 q := by
  rcases h with h | h
  · exact TxComplete.TxP.head h
  · have := h.bounds
    unfold Window
    omega

theorem txp_scratch : ∀ q, Widen TxComplete.TxP q → ¬ Window 0x123fec8 0x50 q :=
  fun _ h => TxP.scratch h

leaf_replay Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete keeping
    Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.TxP for
  framedA decidedA budgetA retryA jmpOutA
  load64RipA pushMov callA entryA readReturnA convertA restoreA runA

section Clock
variable {K : Addr → Prop} {x y z : View}

theorem invokeA {pc ret : Addr} (hK : ∀ q, K q → ¬ Window 0x123fec8 0x50 q)
    (site : NanoTime.Invocation pc ret) (okpc : (pc == 0x202310) = false)
    (other : (pc == 0x205b90) = false)
    (ip : x.pc = pc) (sp : x.regs[4] = 0x123fee0) (nz : mhz x.ram ≠ 0) :
    OtherCert K 19 x (fun y => ∃ tick, CallPost 0x123fec8 ret x tick y) := by
  obtain ⟨d,call,target,after,low⟩ := site
  have off : x.sp - 8 = (0x123fec8 : Addr)+16 := by
    change x.regs[4] - 8 = _
    rw [sp]
    decide
  have timed : boot (memStore x.ram ((0x123fec8 : Addr)+16) ret) = boot x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat,BitVec.reduceAdd]
    omega
  have rate : mhz (memStore x.ram ((0x123fec8 : Addr)+16) ret) = mhz x.ram := by
    apply read_past
    unfold Separate
    simp only [BitVec.reduceToNat,BitVec.reduceAdd]
    omega
  refine AvoidCert.call (Kernel.Proofs.Registry.PC.Avoid.markOther _ _ call okpc unchanged other) 0x206d60 ret target after (by decide) ip ?_ ?_ ?_
  · rw [off]; exact stack8 (by decide) (by decide)
  · rw [off]; exact avoidScratch hK _ (by decide) (by decide) _
  rw [off]
  let callee : View := ⟨0x206d60,x.put 4 ((0x123fec8 : Addr)+16),x.flags,
    memStore x.ram ((0x123fec8 : Addr)+16) ret⟩
  have pre : Caller 0x123fec8 ret callee := by
    refine ⟨rfl,by simp [callee,View.put],⟨by decide,by decide,fun p a b => .inr (.inl ⟨?_,?_⟩)⟩,?_,
      low,word64_at _ _ _,?_⟩
    · simp at a; omega
    · simp at b; omega
    · unfold Separate; simp only [BitVec.reduceToNat]; omega
    · exact rate.symm ▸ nz
  apply (runA hK pre).weaken
  rintro y ⟨tick,h⟩
  have first : boot callee.ram = boot x.ram := timed
  have freq : mhz callee.ram = mhz x.ram := rate
  refine ⟨tick,h.pc,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.sp]; try decide
  · rw [h.ax,first,freq]
  · rw [h.cx,freq]
  · rw [h.dx,first,freq]
  · rw [h.si,first,freq]
  · intro j hj free
    by_cases eq : j = 4
    · subst j
      rw [h.sp,sp]
      decide
    · rw [h.regs j hj (by simp at free; obtain ⟨a,b,c,d⟩ := free; simp [a,b,c,d,eq])]
      simp [callee,View.put,Ne.symm eq]
  · rw [h.flags,first,freq]
  · have e0 : (0x123fec8 : Addr).toNat = 0x123fec8 := rfl
    have e16 : ((0x123fec8 : Addr)+16).toNat = 0x123fed8 := by decide
    refine Frame.trans ?_ (h.frame.mono ?_)
    · exact Frame.afterWrite _ _ ret (Frame.refl _) (by decide)
        fun _ hp a b => hp ⟨by omega,by omega⟩
    · intro p hp a
      exact hp ⟨a.1,by have := a.2; omega⟩

theorem missTickA (hK : ∀ q, K q → ¬ Window 0x123fec8 0x50 q)
    (ip : x.pc = 0x209627) (sp : x.regs[4] = 0x123fee0) (nz : mhz x.ram ≠ 0) :
    OtherCert K 24 x (fun y => ∃ c tick, CallPost 0x123fec8 0x20962c x tick c ∧
      Budget 0x20965d 0x20963e 13 1 c y) := by
  refine (invokeA hK site209627 rfl rfl ip sp nz).bind (k := 5) ?_
  rintro c ⟨tick,post⟩
  exact (budgetA post.pc).weaken fun y h => ⟨c,tick,post,h⟩

end Clock

leaf_replay Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete keeping
    Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.TxP for
  headLoadA setupA

section Entry
variable {K : Addr → Prop} {x u y z : View}

theorem entryAvoid (hK : ∀ q, K q → ¬ Window 0x123fec8 0x50 q)
    (pc : z.pc = 0x2095e0) (sp : z.regs[4] = 0x123ff18)
    (nz : Direct.NanoTime.mhz z.ram ≠ 0) : OtherCert K 33 z (Poll z) := by
  refine ((framedA hK pc sp).bind (k := 4) fun _ h => setupA h).bind (k := 21) ?_
  intro y h
  have rate : Direct.NanoTime.mhz y.ram = Direct.NanoTime.mhz z.ram := by
    rw [h.ram]
    exact (saved_frame z).load ⟨by decide,by decide,fun p lo hi win => by
      unfold Window at win; simp at lo hi; omega⟩
  have first : Direct.NanoTime.boot y.ram = Direct.NanoTime.boot z.ram := by
    rw [h.ram]
    exact (saved_frame z).load ⟨by decide,by decide,fun p lo hi win => by
      unfold Window at win; simp at lo hi; omega⟩
  refine (invokeA hK site209605 rfl rfl h.pc h.sp (by rw [rate]; exact nz)).bind (k := 2) ?_
  rintro c ⟨tick,post⟩
  have k (j : Nat) (hj : j < 32) (ne : j ∉ [0,1,2,6]) : c.regs[j] = y.regs[j] :=
    post.regs j hj ne
  apply AvoidCert.atPc post.pc
  slot_avoid_step (Kernel.Proofs.Registry.PC.Avoid.markOther _ _ ip20960a rfl unchanged rfl) with []
  slot_avoid_step (Kernel.Proofs.Registry.PC.Avoid.markOther _ _ ip20960d rfl unchanged rfl) with [Direct.Form.nop]
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,⟨tick,?_⟩,?_⟩
  · simp; rw [post.sp]; try rfl
  · simp; rw [k 5 (by decide) (by decide),h.bp]; try rfl
  · simp; rw [k 3 (by decide) (by decide),h.bx]; try rfl
  · simp; rw [k 12 (by decide) (by decide),h.r12]; try rfl
  · simp; rw [k 13 (by decide) (by decide),h.r13]; try rfl
  · simp; rw [k 15 (by decide) (by decide),h.r15]; try rfl
  · simp; rw [post.ax,first,rate]
  · rw [← h.ram]; exact post.frame

end Entry

leaf_replay Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete keeping
    Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.TxP for
  statusWordA statusByteA statusLastA incHeadA joinEpilogueA epilogueA movEdiA callStopA
  failCutA

end Kernel.Proofs.Direct.SlotModel.NetRun.TxComplete.Leaf
