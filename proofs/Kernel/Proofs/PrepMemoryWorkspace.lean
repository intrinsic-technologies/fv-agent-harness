import Kernel.Proofs.PrepMemorySecretSites
import Kernel.Proofs.PrepMemorySlots
import Kernel.Proofs.PrepQuietZero
import Kernel.Proofs.PrepMemoryTail

namespace Kernel.Proofs.Direct.PrepMemory
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.World Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.GrubBoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {l : Loader} {e : PlatformEnv} {x y : View} {m r : Ram}
variable {a : Addr} {n : Nat}

theorem top_of_live (fr : Frame (Window 0x123fef8 0x108) m r) : Frame topFrame m r := by
  apply fr.mono
  intro p hp
  unfold topFrame Window at hp
  unfold Window
  omega

theorem source_out (safe : SafeSpan ⟨a,n⟩) :
    a.toNat+n ≤ 0x1200000 ∨ 0x1240000 ≤ a.toNat := by
  have sep := (LoaderSpan.safe_disjoint safe).2.1
  change 0x1600000 ≤ a.toNat ∨ a.toNat+n ≤ 0x1200000 at sep
  omega

def KeySaved (w : InitialWorld) (m : Ram) :=
  memLoad m 0x123ffa0 64 = bump (w.payload 3).size

theorem KeySaved.frame (key : KeySaved w m) (fr : Frame topFrame m r) : KeySaved w r :=
  (top_load fr (by decide) (by decide)).trans key

theorem page_arg (ip : x.pc = 0x20ac2c) (h : Files w l e r x) (key : KeySaved w x.ram) :
    PrepCert.Cert w l 1 x (fun y => y.pc = 0x20ac31 ∧ y.regs[7] = 0x803000 ∧
      Files w l e r y ∧ KeySaved w y.ram) := by
  apply PrepCert.Cert.atPc ip
  prep_step ip20ac2c
  refine .done ⟨rfl,?_,⟨?_,?_,?_,?_,?_,h.slots,h.image,h.bank⟩,key⟩
  · simp
  · simpa using h.sp
  · simpa using h.bp
  · simpa using h.service
  · simpa using h.tools
  · simpa using h.len

theorem page_zero (ip : x.pc = 0x20ac2c) (h : Files w l e r x) (key : KeySaved w x.ram) :
    PrepCert.Cert w l (1+2061) x (fun y => y.pc = 0x20ac36 ∧
      Files w l e (ramWriteZeros r 0x803000 4096) y ∧ KeySaved w y.ram) := by
  refine (page_arg ip h key).bind fun _ arg => ?_
  obtain ⟨pc,ptr,f,k⟩ := arg
  apply (PrepQuiet.kzero pc f.sp ptr f.bank).present.weaken
  rintro y ⟨post,grow⟩
  have frame := clean_stack post.frame (by decide) (.inl (by decide))
  exact ⟨post.pc,f.advance post.sp (post.regs.mono (by simp)) (frame.mono fun _ hp => hp.1)
    (clean_off post.frame (by decide) f.image) (fun p hp => grow p (f.bank p hp)),
    k.frame (top_of_live frame)⟩

theorem size_test {v : Addr} (len : v = bump n) (hn : n < 2^64) (yes no : Addr) :
    (if v == 0 then yes else no) = (if n = 0 then yes else no) := by
  subst v
  by_cases eq : n = 0
  · subst n
    rfl
  · rw [beq_eq_false_iff_ne.mpr (PrepCopy.bump_ne hn eq),ite_eq_right Bool.false_ne_true,ite_eq_right eq]

def workspaceCost : Nat := (1+2061) + 1

theorem clear_to_roles (ip : x.pc = 0x20ac2c) (h : Files w l e (consumeKey l w m) x)
    (key : KeySaved w x.ram) : PrepCert.Cert w l workspaceCost x (RoleStart w l e m) := by
  unfold workspaceCost
  refine (page_zero ip h key).bind fun y page => ?_
  obtain ⟨pc,f,k⟩ := page
  refine PrepCert.Cert.jmp8 ip20ac36 0x20ac67 (by decide +kernel) (by unfold inText; decide) pc ?_
  exact .done ⟨⟨rfl,f.sp,f.bp,f.len,f.tools,f.slots.service,f.slots.toolsSize,f.slots.controllerSize,
    f.slots.controller,f.bank⟩,f.service,f.slots.toolsEnd,
    ⟨f.image,f.slots.params,⟨k,f.slots.count,f.slots.ret⟩,f.bank⟩⟩

end Kernel.Proofs.Direct.PrepMemory
