import Kernel.Proofs.PrepMemoryRecordRun
import Kernel.Proofs.PrepCopyBanks
import Kernel.Proofs.PrepRamGuards
import Kernel.Proofs.BootFrames

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {m r t : Ram}
variable {p a dst d ret : Addr} {n : Nat}

abbrev OffStack := Outside 0x1220000 0x1240000

theorem off_stack (h : away p) : OffStack p := by
  unfold away at h
  unfold OffStack Outside
  omega

theorem off_call (p : Addr) (h : OffStack p) : ¬ Window 0x123fee0 16 p := by
  unfold OffStack Outside at h
  unfold Window
  omega

structure Saved (w : InitialWorld) (e : PlatformEnv) (m r : Ram) : Prop where
  image : Frame OffStack m r
  params : PrepParams.Result e r
  stack : FinalStack w r
  bank : Bank r

theorem Saved.erase (h : Saved w e m r)
    (after : Frame (fun p => ¬ Window 0x123fee0 16 p) (ramWriteZeros r d n) t)
    (back : Bank t) (below : d.toNat+n ≤ 0x1200000) :
    Saved w e (ramWriteZeros m d n) t := by
  have keep : Frame (Window 0x123fef8 (0x1240000-0x123fef8)) r t := by
    intro p hp
    unfold Window at hp
    rw [after p (by unfold Window; omega),writeZeros_eq,peek_put _ _ _ _ _ (by omega),
      ite_eq_right (by omega)]
  refine ⟨?_,h.params.frame (keep.mono ?_),h.stack.frame (keep.mono ?_),back⟩
  · refine Frame.trans ?_ (after.mono off_call)
    intro p hp
    rw [writeZeros_eq,writeZeros_eq,peek_put _ _ _ _ _ (by omega),peek_put _ _ _ _ _ (by omega)]
    split
    · rfl
    · exact h.image p hp
  · intro p hp
    unfold Window at *
    omega
  · intro p hp
    unfold topFrame Window at hp
    unfold Window
    omega

structure Ends (w : InitialWorld) (x : View) : Prop where
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  service : x.regs[3] = bump (0x900000+w.elfService.size)
  tools : x.regs[13] = bump (0xb00000+w.elfTools.size)
  controller : x.regs[15] = bump (0xd00000+w.elfController.size)

theorem Ends.kept (h : Ends w x) (keep : KeepsRegs [0,1,2,6,7] x.regs y.regs) :
    Ends w y :=
  ⟨(keep 4 (by decide) (by decide)).trans h.sp,(keep 5 (by decide) (by decide)).trans h.bp,
    (keep 3 (by decide) (by decide)).trans h.service,(keep 13 (by decide) (by decide)).trans h.tools,
    (keep 15 (by decide) (by decide)).trans h.controller⟩

abbrev SeedPost (x y : View) :=
  PrepCopy.CallPost 0x20ad28 0x801000 0x801000 0x123fef8 40 x y

theorem SeedPost.input (post : SeedPost x y) (last : Ends w x) (saved : Saved w e m x.ram) :
    RecordInput w y := by
  have k := last.kept (y := y) (post.regs.mono (by intro i; simp; omega))
  refine ⟨post.pc,k.sp,k.bp,k.service,k.tools,k.controller,saved.stack.frame ?_,post.backed saved.bank⟩
  apply post.frame.mono
  intro p hp
  unfold topFrame Window at hp
  change ¬ Window 0x801000 40 p ∧ ¬ Window 0x123fee0 16 p
  unfold Window
  omega

theorem SeedPost.apart (post : SeedPost x y) (before : Frame OffStack m x.ram) :
    Frame (fun p => OffStack p ∧ ¬ Window 0x801000 40 p) m y.ram := by
  intro p hp
  exact (post.frame p ⟨hp.2,off_call _ hp.1⟩).trans (before p hp.1)

structure Written (w : InitialWorld) (l : Loader) (e : PlatformEnv) (m : Ram) (y : View) : Prop where
  pc : y.pc = 0x20ae31
  sp : y.regs[4] = 0x123fef0
  bp : y.regs[5] = 0x123fff0
  stack : FinalStack w y.ram
  image : Frame OffStack (prepared l w e m) y.ram

theorem Written.output [NetworkConfig] {original : Ram} (done : Written w l e m y) (hw : valid w)
    (h : l.Valid w e m) (pool : Frame c6iMetalLayout.ramfsPool.contains original m) :
    Output w l e original y := by
  refine ⟨done.pc,done.sp,done.bp,?_,done.stack.ret,
    Placed.of_frame hw h pool (done.image.mono fun _ hp => off_stack hp)⟩
  rw [(key_length hw).1]
  exact done.stack.key

theorem SeedPost.records (post : SeedPost x y) (hw : valid w) (h : l.Valid w e m)
    (last : Ends w x) (saved : Saved w e (relocateAll l w m) x.ram) :
    PrepCert.Cert w l recordCost y (Written w l e m) := by
  have input := post.input last saved
  apply (records_run input).weaken
  intro z hz
  refine ⟨hz.pc,hz.sp,hz.bp,?_,?_⟩
  · rw [hz.ram]
    exact input.stack.written
  · rw [hz.ram]
    exact records_post hw h saved.params.seed saved.params.epoch post.copied (post.apart saved.image)

end Kernel.Proofs.Direct.PrepMemory
