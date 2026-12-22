import Kernel.Proofs.RoleLoaderJournalFrames

namespace Kernel.Proofs.Direct.RoleLoader.Journal
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees
open LoaderBoundary.Direction (Guard)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

structure PopFrame (i : Fin 16) (entry sp : Addr) (x y : View) : Prop where
  pc : y.pc = 0x201876
  stack : y.regs[4] = 0x123ff18
  result : y.regs[0] = 0
  saved : UserCopy.Words 0x123ff18 0x2016c0 x y.ram
  context : Context y.ram i entry sp
  brk : UserAlloc.BrkBounds y.ram i

variable {w : InitialWorld} {r : Role} {i : Fin 16} {entry sp endVa : Addr}
  {x y z t a : View} {pid : BitVec 32}

theorem PopFrame.returned (h : PopFrame i entry sp x y)
    (out : UserCopy.Returned 0x123ff18 0x2016c0 x y z)
    (frame : Frame (OutsideTail i) a.ram y.ram) : BootTail i entry sp x a z := by
  refine ⟨⟨out.pc,out.sp,out.bx,out.bp,out.r12,out.r13,out.r14,out.r15,?_⟩,?_,?_,?_⟩
  · exact (out.regs 0 (by decide) (by decide)).trans h.result
  · rw [out.mem]; exact h.context
  · rw [out.mem]; exact h.brk
  · rw [out.mem]; exact frame

theorem publish_context (pc : y.pc = 0x20181a) (rsp : y.regs[4] = 0x123ff00)
    (bx : y.regs[3] = proc i) (info : y.regs[15] = 0x123ff50)
    (read : memLoad y.ram 0x123ff58 64 = endVa)
    (lo : 0x100000000 ≤ endVa.toNat) (hi : endVa.toNat ≤ 0x102000000)
    (tfSaved : Saved y.ram i entry sp) (fx : Fx y.ram (proc i)) (old : Counters y.ram pid)
    (words : UserCopy.Words 0x123ff18 0x2016c0 x y.ram) :
    Guard 16 y (fun z => PopFrame i entry sp x z ∧ Frame (TailKeep i) y.ram z.ram) := by
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.boot_mode pc bx tfSaved fx old).bind (m := 6) fun z mode => ?_
  have arg := (mode.regs 3 (by decide) (by decide)).trans bx
  obtain ⟨area,value⟩ := mode.bound info read
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.break_stores mode.pc arg area value lo hi).bind (m := 3) fun t written => ?_
  have stack := (written.regs 4 (by decide) (by decide)).trans
    ((mode.regs 4 (by decide) (by decide)).trans rsp)
  have f := tail_frame mode written
  have keep : UserCopy.Words 0x123ff18 0x2016c0 x t.ram := by
    refine words.frame boot_stack.saved (f.mono ?_)
    intro p hp
    have := proc_nat i
    unfold Window at hp
    simp only [BitVec.reduceToNat] at hp
    unfold TailKeep Window
    omega
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.zero_result written.pc).bind
    (m := 2) fun u ok => ?_
  obtain ⟨ip,zero,rsp',mem⟩ := ok
  apply (LoaderBoundary.Direction.Checked.RoleLoader.Journal.release (s := 0x123fef0)
    ip (rsp'.trans stack)).weaken
  intro v out
  refine ⟨⟨out.pc,out.sp,out.value.trans zero,?_,?_,?_⟩,?_⟩
  · rw [out.mem,mem]; exact keep
  · rw [out.mem,mem]; exact written.context mode.context
  · rw [out.mem,mem]; exact written.bounds.brk
  · rw [out.mem,mem]; exact f

variable [Kernel.Proofs.NetworkConfig]

theorem reset_context (pc : y.pc = 0x2017ca) (rsp : y.regs[4] = 0x123ff00)
    (bp : y.regs[5] = 0x123ff40) (bx : y.regs[3] = proc i)
    (ip : y.regs[14] = entry) (info : y.regs[15] = 0x123ff50)
    (userSP : memLoad y.ram 0x123ff10 64 = sp)
    (clear : Bytes y.ram (tf i).toNat 176 (fun _ => 0))
    (root : memLoad y.ram (proc i + 0x2d8) 64 = c6iMetalLayout.slotPml4 i)
    (read : memLoad y.ram 0x123ff58 64 = endVa)
    (lo : 0x100000000 ≤ endVa.toNat) (hi : endVa.toNat ≤ 0x102000000)
    (code : Immutable y.ram) (old : Counters y.ram pid)
    (words : UserCopy.Words 0x123ff18 0x2016c0 x y.ram) :
    Guard (11 + (PrepCopy.Bus.cost 512 + 16)) y
      (fun z => PopFrame i entry sp x z ∧ Frame (OutsideTail i) y.ram z.ram) := by
  have start := LoaderBoundary.Direction.Checked.RoleLoader.Journal.reset_stores pc bx ip boot_stack.scratch
    (by rw [rsp]; rfl) (by rw [bp]; rfl) userSP
  refine start.bind fun z call => ?_
  refine (LoaderBoundary.Direction.Checked.RoleLoader.Journal.reset_copy call boot_stack.scratch code clear root).bind fun u post => ?_
  have ctr : Counters u.ram pid := by
    refine old.frame (post.frame.mono ?_)
    intro p hp
    have := proc_nat i
    unfold Controls at hp
    unfold OutsideReset ContextRegion SavedRegion Window
    simp only [BitVec.reduceToNat]
    omega
  have upper : Frame (Window 0x123ff18 72) y.ram u.ram := by
    apply post.frame.mono
    intro p hp
    have := proc_nat i
    unfold Window at hp
    unfold OutsideReset ContextRegion SavedRegion Window
    simp only [BitVec.reduceToNat]
    omega
  have keep : UserCopy.Words 0x123ff18 0x2016c0 x u.ram := by
    refine words.frame boot_stack.saved (upper.mono ?_)
    intro p hp
    unfold Window at hp ⊢
    simp only [BitVec.reduceToNat] at hp
    omega
  have bound : memLoad u.ram 0x123ff58 64 = endVa := by
    refine (upper.load ?_).trans read
    simp [Inside,Window]
    intros
    omega
  have arg := (post.regs 3 (by decide) (by decide)).trans bx
  have address := (post.regs 15 (by decide) (by decide)).trans info
  apply (publish_context post.pc post.stack arg address bound lo hi post.saved post.fx ctr keep).weaken
  intro v out
  refine ⟨out.1,?_⟩
  refine (post.frame.mono (fun _ hp => hp.1)).trans (out.2.mono ?_)
  exact fun _ hp => ⟨fun m => hp.1.2 (.inr (.inr m)),hp.2⟩

def resetCost := clearTfCost + (11 + (PrepCopy.Bus.cost 512 + 16))

theorem prepare_return (h : VectorPlaced w r x t) :
    Guard resetCost t (fun v => Present v.ram ∧ Frame (FinishKeep r.slot) t.ram v.ram ∧
      ∃ (a y : View), PopFrame r.slot (memLoad t.ram 0x123ff50 64) 0x103feffc0 a v ∧
        Frame (OutsideTail r.slot) y.ram v.ram) := by
  have clear := LoaderBoundary.Direction.Checked.RoleLoader.Journal.clear_tf
    h.pc h.ok h.regs h.state.info
  unfold resetCost
  refine (guard_present clear h.state.data.present).bind ?_
  rintro y ⟨post,pres⟩
  have frame : Frame (FinishKeep r.slot) t.ram y.ram := post.frame.mono fun _ => FinishKeep.clear
  have d := h.state.data.finish frame pres
  have saved := h.state.saved.frame (post.frame.mono fun _ => TfKeep.saved)
  obtain ⟨a,words⟩ := saved.commit
  have top := (post.frame.load (a := 0x123ff10) (n := 64) (TfKeep.top r.slot)).trans h.top
  have tail := reset_context post.pc post.regs.sp post.regs.bp post.regs.bx post.entry
    post.info top post.zero saved.root rfl saved.lo saved.hi d.code d.counters words
  refine (guard_present tail pres).weaken ?_
  rintro z ⟨⟨out,f⟩,back⟩
  exact ⟨back,frame.trans (f.mono fun _ => FinishKeep.tail),a,y,out,f⟩

end Kernel.Proofs.Direct.RoleLoader.Journal
