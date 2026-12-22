import Kernel.Proofs.PrepMemoryClear
import Kernel.Proofs.PrepMemoryRoleFrame

namespace Kernel.Proofs.Direct.PrepMemory
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {m r t : Ram}
variable {p a d dst ret : Addr} {n : Nat} {x y : View}

def live (p : Addr) := Window 0x123fef8 0x108 p ∧ Outside 0x123ffa0 0x123ffb0 p

structure Slots (w : InitialWorld) (l : Loader) (e : PlatformEnv) (m : Ram) : Prop where
  params : PrepParams.Result e m
  service : (memLoad m 0x123ff50 32).setWidth 64 = source l 0
  host : (w.payload 3).size ≠ 0 → (memLoad m 0x123ff60 32).setWidth 64 = source l 2
  hostSize : (memLoad m 0x123ff88 32).setWidth 64 = bump (w.payload 3).size
  controllerSize : (memLoad m 0x123ff8c 32).setWidth 64 = bump w.elfController.size
  toolsSize : memLoad m 0x123ff98 64 = bump w.elfTools.size
  count : memLoad m 0x123ffb0 64 = bump 4
  controller : memLoad m 0x123ffb8 64 = source l 3
  toolsEnd : memLoad m 0x123ffc0 64 = bump (0xb00000+w.elfTools.size)
  ret : memLoad m 0x123fff8 64 = 0x20034b

theorem live_load (hf : Frame live m r) (a : Addr) (n : Nat)
    (lo : 0x123fef8 ≤ a.toNat) (hi : a.toNat+n/8 ≤ 0x1240000)
    (out : a.toNat+n/8 ≤ 0x123ffa0 ∨ 0x123ffb0 ≤ a.toNat) :
    memLoad r a n = memLoad m a n := by
  apply hf.load
  refine ⟨by omega,by omega,?_⟩
  intro p hp hi
  unfold live Window Outside
  omega

theorem Slots.frame (h : Slots w l e m) (hf : Frame live m r) : Slots w l e r := by
  refine ⟨h.params.frame ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    apply hf
    unfold live Window Outside
    unfold Window at hp
    omega
  · rw [live_load hf 0x123ff50 32 (by decide) (by decide) (by decide),h.service]
  · intro ne
    rw [live_load hf 0x123ff60 32 (by decide) (by decide) (by decide),h.host ne]
  · rw [live_load hf 0x123ff88 32 (by decide) (by decide) (by decide),h.hostSize]
  · rw [live_load hf 0x123ff8c 32 (by decide) (by decide) (by decide),h.controllerSize]
  · rw [live_load hf 0x123ff98 64 (by decide) (by decide) (by decide),h.toolsSize]
  · rw [live_load hf 0x123ffb0 64 (by decide) (by decide) (by decide),h.count]
  · rw [live_load hf 0x123ffb8 64 (by decide) (by decide) (by decide),h.controller]
  · rw [live_load hf 0x123ffc0 64 (by decide) (by decide) (by decide),h.toolsEnd]
  · rw [live_load hf 0x123fff8 64 (by decide) (by decide) (by decide),h.ret]

structure Files (w : InitialWorld) (l : Loader) (e : PlatformEnv) (r : Ram) (x : View) : Prop where
  sp : x.regs[4] = 0x123fef0
  bp : x.regs[5] = 0x123fff0
  service : x.regs[3] = bump (0x900000+w.elfService.size)
  tools : x.regs[14] = source l 1
  len : x.regs[15] = bump w.elfService.size
  slots : Slots w l e x.ram
  image : Frame OffStack r x.ram
  bank : Bank x.ram

theorem Files.advance (h : Files w l e r x) (sp : y.regs[4] = 0x123fef0)
    (regs : KeepsRegs [0,1,2,4,6,7,12,13] x.regs y.regs)
    (stack : Frame live x.ram y.ram) (image : Frame OffStack t y.ram) (bank : Bank y.ram) :
    Files w l e t y :=
  ⟨sp,(regs 5 (by decide) (by decide)).trans h.bp,(regs 3 (by decide) (by decide)).trans h.service,
    (regs 14 (by decide) (by decide)).trans h.tools,(regs 15 (by decide) (by decide)).trans h.len,
    h.slots.frame stack,image,bank⟩

theorem Files.spill (h : Files w l e r x) (sp : y.regs[4] = 0x123fef0)
    (regs : KeepsRegs [0,1,2,4,6,7,12,13] x.regs y.regs) (v : Addr)
    (ram : y.ram = memStore x.ram a v)
    (lo : 0x123ffa0 ≤ a.toNat) (hi : a.toNat + 8 ≤ 0x123ffb0) :
    Files w l e r y := by
  apply h.advance sp regs
  · rw [ram]
    apply Frame.afterWrite _ _ _ (.refl _) (by omega)
    intro p hp hl hu
    unfold live Outside at hp
    omega
  · rw [ram]
    apply Frame.afterWrite _ _ _ h.image (by omega)
    intro p hp hl hu
    unfold OffStack Outside at hp
    omega
  · rw [ram]
    exact LoaderSpan.backed_store h.bank _ _

theorem Files.move (h : Files w l e r x) (call : PrepCopy.CallPost ret dst d a n x y)
    (safe : SafeSpan ⟨a,n⟩) (out : d.toNat+n ≤ 0x1200000 ∨ 0x1240000 ≤ d.toNat) :
    Files w l e (ramWriteBytes r d (ramReadBytes r a n)) y := by
  refine h.advance call.sp (call.regs.mono (by simp)) (call.frame.mono ?_)
    (call.snapshot_frame (h.image.mono ?_) (h.image.mono fun _ hp => hp.1) off_call)
    (call.backed h.bank)
  · intro p hp
    unfold live Window at *
    omega
  · exact fun _ hp => off_stack (safe_away safe hp)

theorem clean_stack (fr : Frame (fun p => ¬ Window 0x123fee0 16 p) (ramWriteZeros m d n) t)
    (fit : d.toNat+n ≤ 2^64) (out : d.toNat+n ≤ 0x1200000 ∨ 0x1240000 ≤ d.toNat) :
    Frame (Window 0x123fef8 0x108) m t := by
  intro p hp
  unfold Window at hp
  rw [fr p (by unfold Window; omega),writeZeros_eq,peek_put _ _ _ _ _ fit,ite_eq_right (by omega)]

theorem clean_off (fr : Frame (fun p => ¬ Window 0x123fee0 16 p) (ramWriteZeros m d n) t)
    (fit : d.toNat+n ≤ 2^64) (hf : Frame OffStack r m) :
    Frame OffStack (ramWriteZeros r d n) t :=
  ((Region.zeros d n (P := fun _ => True) ⟨fit,fun _ hn => False.elim (hn trivial)⟩).frame hf).trans
    (fr.mono off_call)

theorem Files.clean (h : Files w l e r x) (post : Cleared ret d n x y)
    (fit : d.toNat+n ≤ 2^64) (out : d.toNat+n ≤ 0x1200000 ∨ 0x1240000 ≤ d.toNat) :
    Files w l e (ramWriteZeros r d n) y :=
  h.advance post.sp (post.regs.mono (by simp))
    ((clean_stack post.image fit out).mono fun _ hp => hp.1)
    (clean_off post.image fit h.image) post.bank

end Kernel.Proofs.Direct.PrepMemory
